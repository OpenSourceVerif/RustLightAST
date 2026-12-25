# RustLight 的 Lean 版本

从 Rust 源码到运行结果的完整流程，只有一棵语法树：解析得到它，类型检查把它补全，借用检查和解释器直接在它上面工作。前端、检查器和求值器照 `theories/frontend`、`theories/elab`、`theories/semantics` 写。裸指针、`unsafe`、静态变量、`Cell` 一类的类型、别名规则和借用检查是 Lean 版本加上的。

和 Isabelle 版本的不同之处、需要讨论的问题，都在 [docs-lean/differences.md](../docs-lean/differences.md)。

## 流程

| 阶段 | 做什么 | 拒绝时的输出 |
| --- | --- | --- |
| `parse` | 源码变成语法树 | `* refused (parse)`，整个文件都不能运行 |
| `resolve` | 名字换成完整路径，局部变量编号 | `refused (resolve in 函数): 原因` |
| `type` | 推断类型，写出隐式的转换、再借用和方法的接收者；检查 `unsafe` | `refused (type in 函数): E0308 ...` |
| `instance` | 从入口函数开始，收集要用到的函数实例、常量、静态变量和 `Drop` 实现 | `refused (instance ...)` |
| `borrow` | 逐个实例检查初始化、移动、可变性和借用 | `refused (borrow in 函数): E0499 ...` |
| 运行 | 带 fuel 的求值器 | 返回值、`panic 原因`、`ub 种类`、`stuck`、`out of fuel` |

前五步都在运行之前，相当于 rustc 的编译期；最后一步相当于 Miri。

## 目录

| 位置 | 内容 | 对应的 Isabelle 理论 |
| --- | --- | --- |
| `RustLight/Surface/` | 语法树、标准库里已知的类型和函数的列表 | `theories/base`、`theories/syntax` |
| `RustLight/Frontend/` | 词法分析、解析、打印 | `theories/frontend` |
| `RustLight/Elab/` | 名字解析、类型推断、实例检查 | `theories/elab` |
| `RustLight/Elab/Library.lean`、`Prelude.lean` | 标准库函数的签名；用 Rust 写的部分标准库 | 无 |
| `RustLight/Borrow/` | 借用检查 | 无 |
| `RustLight/Semantics/Values.lean`、`Events.lean` | 值、运行结果、整数运算 | `RL_Values`、`RL_Events` |
| `RustLight/Semantics/Memory.lean` | 内存、读写、clone、drop、作用域结束 | `RL_Store`、`RL_Cleanup` |
| `RustLight/Semantics/Borrows.lean` | 别名规则（Tree Borrows） | 无 |
| `RustLight/Semantics/Pattern.lean`、`Capture.lean` | 按类型读写和取引用，模式，闭包的捕获 | `RL_Semantics`、`RL_Execute` 的前半 |
| `RustLight/Semantics/Program.lean` | 收集函数实例 | `RL_Execute.prepare_call` |
| `RustLight/Semantics/Builtin.lean` | 标准库函数的行为 | 无 |
| `RustLight/Semantics/Execute.lean`、`Run.lean` | 求值器、从源码到结果 | `RL_Execute`、`RL_Semantics` |
| `RustLight/Proofs/` | 内存的性质，见下 | `RL_Stack_Props`、`RL_Cleanup_Props` 的一部分 |
| `Main.lean` | 命令行程序 `rustlight` | `Rust_Import` |

## 编译和运行

需要 elan；Lean 版本由 `lean-toolchain` 固定为 4.35.0。

```
cd theories-lean
lake build
.lake/build/bin/rustlight FILE.rs            # 运行文件里所有没有参数的函数
.lake/build/bin/rustlight DIRECTORY case_a   # 多个文件的 crate，只运行 case_a
.lake/build/bin/rustlight --no-borrow-check FILE.rs   # 跳过借用检查，看不合法的程序运行时会怎样
```

每个函数输出一行：名字，然后是结果。返回值后面的 `, leaks` 表示结束时还有没释放的堆内存；这在 Rust 里合法，例如 `Box::leak` 和 `Rc` 的环。

## 内存模型

内存是三个只增不减的序列：栈槽 `stack_slots`、堆单元 `heap_cells`、静态单元 `static_cells`。每一项存一个完整的值，或者标成：

- `Moved`：没有值，可以重新写入；
- `Dead`：已经结束，任何访问都是错误。

编号不会重复使用，所以指向已结束存储的指针总能被发现。

**值是树，不是字节。** 没有布局、大小和数值地址。指针是“单元 + 路径”，例如 `x.a[2]` 是 `x` 的单元加上 `.a` 和 `[2]`；切片再加上起点和长度。部分移出后，原来的位置留下 `VHole`，未初始化的内存也是 `VHole`。

**裸指针**和引用用同一种指针，可以在数组内移动。区别在什么时候要求目标还在：引用在解引用和复制时就要求，裸指针在读写、取字段或下标时才要求，所以 `&raw const *p` 对悬空的 `p` 也合法。换类型读取只在值的树能直接换算时有结果，例如同样大小的整数之间；需要看字节的时候输出 `stuck`。

**别名规则**是单独的一层，照 Miri 1.94 的 Tree Borrows。每个存储记着从它借出的引用，每个引用对值的每一部分有一个权限；一次访问会改变其他引用的权限，不允许的访问是 `ub alias`。引用和 `Box` 每次移动、复制或传给函数，都换一个新标签（`retag`），藏在结构体、枚举和数组里的也一样；作为参数时，在函数返回之前受到保护。`Mem.aliasing := false` 可以关掉这一层，其余部分不受影响。

**未定义行为**按种类输出：

| 输出 | 意思 |
| --- | --- |
| `ub dangling` | 存储已经结束 |
| `ub uninit` | 读没有初始化或已经移走的值 |
| `ub bounds` | 越过数组的边界 |
| `ub null` | 指针没有指向任何存储 |
| `ub alias` | 违反别名规则 |
| `ub readonly` | 写常量或不可变的静态变量 |
| `ub free` | 释放两次，或者释放的不是一整块堆内存 |
| `ub invalid` | 类型不允许的值，例如 `bool` 是 2 |

`stuck` 表示语义没有定义这种情况，不说明程序有错。

生命周期不在内存模型里：标注和借用检查属于 `borrow` 阶段，运行时只有存储是否结束和别名规则。

**已知的限制**，都用 rustc 或 Miri 对照过：

| 写法 | rustc 或 Miri | Lean |
| --- | --- | --- |
| 需要看字节的转换，例如 `[u8; 4]` 到 `u32` | 能运行 | `stuck` |
| 指针转成整数 | 能运行 | `stuck` |
| `size_of`、`align_of` | 能运行 | 不支持，拒绝 |
| `wrapping_sub` 把指针移到分配的前面 | 能运行，不读写就合法 | `stuck` |
| 用 `p.add(1)` 从结构体的一个字段走到下一个 | 能运行，但布局没有保证 | `ub bounds` |
| `copy_nonoverlapping` 的两段重叠 | 未定义行为，单独一种 | `ub bounds` |

前四种需要字节、布局或数值地址。别名规则有两处没有做，可能漏报：函数返回时对参数引用的一次隐含访问；移动闭包时，它捕获的引用不换标签。

## 已证明的性质

在 `RustLight/Proofs/`，没有 `sorry`：

- `dead_access`：对已结束的存储，读、写、移动都得到 `dangling`。
- `peek_write`、`write_entry`：写入的值能读回，其他单元不变。
- `read_after_move`：移走之后再读得到 `uninit`。
- `alloc_slot_entry`、`retire_slot_entry`：分配得到新的槽，结束一个槽只影响它自己。
- `all_grow`、`dangling_forever`：**任何**表达式的求值，包括函数调用、闭包和用户定义的 `Drop`，都不会让已经结束的存储恢复。所以悬空指针不论隔多久再用都能发现。
- `write_disables`、`disabled_forever`、`frozen_no_write` 等：别名规则的权限。别人写过之后，引用失去权限，并且不会恢复；共享引用不能写。
- `access_forget`：没有人再用的标签可以删去，其他访问的结果不变。循环靠这一点清理标签，否则会越来越慢。

## 测试

需要 Python 3 和 rustc 1.94.0，在仓库根目录运行；`random_alias.py` 和更新缓存时的 `memory.py` 还需要 Miri。rustc 一侧都用 edition 2024，打开溢出检查。

| 命令 | 内容 |
| --- | --- |
| `python3 tests-lean/check.py` | 固定的测试，见下 |
| `python3 tests-lean/random_test.py [个数 [种子]]` | 随机生成的函数，和 rustc 比较结果 |
| `python3 tests-lean/random_alias.py [个数 [种子]]` | 随机生成的 unsafe 程序，和 Miri 比较返回值或未定义行为的种类 |
| `python3 tests-lean/random_borrow.py [个数 [种子]]` | 随机生成的安全程序，大约一半违反借用规则；和 rustc 比较是否接受、错误码和返回值 |
| `python3 tests-lean/coverage.py [编号...] [-v]` | 覆盖表的 212 个特性，结果写到 [STATUS.md](../tests-lean/coverage/STATUS.md) |
| `python3 tests-lean/memory.py [文件名前缀...] [-v]` | 内存模型的 670 个用例，结果写到 [STATUS.md](../tests-lean/memory/STATUS.md) |

`check.py` 检查：

- 从 Rust 源码运行的函数，返回值和 panic 的原因要和 rustc 相同，并且分配的内存全部释放。
- `experiments/elab_diff_test` 的 139 个用例，检查器的判断要和那里记录的相同。
- 25 个 rustc 会拒绝的程序，要在运行前拒绝或在运行时发现。
- 40,860 条整数运算，覆盖 12 种整数类型在边界附近的值。

`tests-lean/coverage/` 里每个特性至少有一个 Rust 源文件，可以超出目前支持的范围。文件开头的注释写明特性的编号，以及 rustc 应当报的错误或退出码。

`tests-lean/memory/` 按主题分组，文件名的结尾说明应有的结果：

- `X.rs`：正常运行，结果和 rustc、Miri 相同。
- `X__ub.rs`：rustc 接受，Miri 报告未定义行为，每个用例写明种类。
- `X__rejected.rs`：rustc 拒绝，每个用例写明错误码。
