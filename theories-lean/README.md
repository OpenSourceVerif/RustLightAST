# RustLight 的 Lean 版本

从 Rust 源码到运行结果的完整流程，只有一棵语法树：解析得到它，类型检查把它补全，借用检查和解释器直接在它上面工作。前端、检查器和求值器照 `theories/frontend`、`theories/elab`、`theories/semantics` 写。裸指针、`unsafe`、静态变量、`Cell` 一类的类型、别名规则和借用检查是 Lean 版本加上的。

和 Isabelle 版本的不同之处、需要讨论的问题，都在 [docs-lean/differences.md](../docs-lean/differences.md)。

## 流程

```
Rust 源码
  → 解析                        得到语法树
  → 建环境                      函数表、类型表、常量表，加上标准库
  → 从入口函数开始，逐个函数实例循环：
        名字解析 → 类型检查 → 找出它用到的其他函数实例 ↺
  → Program                     所有用到的函数实例，函数体仍是同一种语法树
  → 借用检查
  → 求值器 ⇄ 内存模型
  → 返回值 / panic / ub
```

每一步不接受程序时的输出：

| 阶段 | 做什么 | 输出 |
| --- | --- | --- |
| `parse` | 源码变成语法树 | `* refused (parse)`，整个文件都不能运行 |
| `resolve` | 名字换成完整路径，局部变量编号 | `refused (resolve in 函数): 原因` |
| `type` | 推断类型，写出隐式的转换、再借用和方法的接收者；检查 `unsafe` | `refused (type in 函数): E0308 ...` |
| `instance` | 收集要用到的函数实例、常量、静态变量和 `Drop` 实现 | `refused (instance ...)` |
| `borrow` | 逐个实例检查初始化、移动、可变性和借用 | `refused (borrow in 函数): E0499 ...` |
| 运行 | 带 fuel 的求值器 | 返回值、`panic 原因`、`ub 种类`、`stuck`、`out of fuel` |

前五步都在运行之前，相当于 rustc 的编译期；最后一步相当于 Miri。没有用到的函数不检查。

## 目录

按依赖的顺序排列，后面的文件夹只用到前面的，所以也可以按这个顺序读。每个文件的开头说明它做什么、和 Isabelle 有什么不同。

| 位置 | 内容 | 对应的 Isabelle 理论 |
| --- | --- | --- |
| **`Syntax/`** | **唯一的语法树** | `theories/base`、`theories/syntax` |
| `IntTy`、`Ident`、`Builtins` | 整数类型；名字和符号表；语义直接认识的标准库类型和函数 | `RL_Types`、`RL_Ident` |
| `AST` | 类型、模式、表达式、语句、项 | `RL_Ops`、`RL_Types`、`RL_Syntax` |
| `Traversal` | 遍历和改写语法树的工具 | `RL_Syntax_Util` |
| **`Frontend/`** | **源码到语法树** | `theories/frontend` |
| `Lexer`、`ParseTypes`、`ParseItems`、`ParseExpr`、`Attributes`、`Parser` | 词法分析和解析 | 同名的理论 |
| `ExprPrecedence`、`Printer` | 运算符的优先级；语法树变回源码 | 同名的理论 |
| **`Library/`** | **标准库** | 无 |
| `Signatures` | 语义直接认识的函数的签名 | 无 |
| `Prelude`、`rust/*.rs` | 用 Rust 写的部分，每个 `.rs` 文件是一个模块；`rust/templates/` 是整数和原子类型的模板 | 无 |
| `Derive` | `derive` 生成的实现 | 无 |
| **`Elab/`** | **名字解析和类型检查** | `theories/elab` |
| `Blocks`、`Env` | 块里的项；环境里的表和路径的查找 | `RL_Env` |
| `Constants`、`Discriminants` | 运行前就要知道的值：数组长度、枚举的编号 | 无 |
| `Resolve` | 名字解析 | `RL_Resolve` |
| `Types`、`Unify`、`Infer` | 不需要推断的类型规则；类型变量和合一；基本表达式的推断 | `RL_Typing` |
| `Instances` | 泛型函数和 trait 的实现 | `RL_Instances` |
| `Coerce`、`Methods`、`Capture` | 隐式转换；方法的查找；闭包捕获什么 | 无；`Capture` 对应 `RL_Closure` |
| `InferInstance`、`Declarations`、`Unsafe`、`CheckInstance` | 其余表达式的推断；声明和 `unsafe` 的检查；检查一个函数实例 | `RL_Check_Instance` |
| **`Memory/`** | **内存模型** | `theories/semantics/memory` |
| `Values`、`Outcome` | 指针和值；一次求值怎样结束 | `RL_Values`、`RL_Events` |
| `Layout` | 类型的大小、对齐、字段的偏移 | 无 |
| `TreeBorrows` | 别名规则 | 无 |
| `Store` | 内存的状态 | `RL_Store` 的状态部分 |
| `Encode`、`Bytes` | 值和字节互相转换；路径、偏移和数值地址互相换算 | 无 |
| `Access`、`Cleanup` | 分配、读、写、移动、取引用；clone、drop、作用域结束 | `RL_Store`、`RL_Ownership`、`RL_Place`、`RL_Cleanup` |
| **`Program/`** | **要运行的程序** | |
| `Lengths`、`Collect` | 用类型的大小算数组长度；收集函数实例 | `RL_Generic.prepare_call` |
| `Places` | 借用检查和求值器共用的判断：哪些表达式是位置，哪些借用指向常量 | `RL_Basic` 的一部分 |
| **`BorrowCheck/`** | **借用检查** | 无 |
| `Types`、`Signature` | 带区域的类型和函数签名 | 无 |
| `Graph`、`Build`、`Lower` | 控制流图；造图的工具；从表达式到图 | 无 |
| `Moves`、`Loans`、`Packed`、`Check` | 初始化、移动和可变性；借用；`repr(packed)`；合起来 | 无 |
| **`Eval/`** | **求值器** | `theories/semantics` |
| `Operators`、`Pattern` | 运算；按类型读写、取引用和匹配模式 | `RL_Events`、`RL_Place`、`RL_Basic` |
| `Builtin`、`Passing` | 标准库函数的行为；通过转换过的函数指针调用时，参数能不能这样传 | 无 |
| `Execute` | 表达式、语句和函数调用 | `RL_Semantics`、`RL_Generic`、`RL_Closure` |
| **`Run`** | 从源码到结果，把上面的步骤连起来 | |
| **`WholeCrate/`** | **一次检查整个 crate**，只支持没有泛型的部分。运行程序不用它，只用来和 Isabelle 的用例比较 | `RL_Surface`，`RL_Resolve` 和 `RL_Typing` 的最后部分 |
| **`Proofs/`** | **证明**，见[已证明的性质](#已证明的性质) | `theories/semantics/proofs` 的一部分 |

命令行程序 `rustlight` 在 `Main.lean`，对应 `Rust_Import`。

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

目标是支持裸指针和其他 unsafe Rust，并且能指出未定义行为。判断的依据是 Miri（Tree Borrows），布局的依据是 rustc 1.94 的 64 位目标。

### 存储和值

内存是三个只增不减的序列：栈槽 `stack_slots`、堆单元 `heap_cells`、静态单元 `static_cells`。每一项存一个完整的值，或者标成：

- `Moved`：没有值，可以重新写入；
- `Dead`：已经结束，任何访问都是错误。

编号不会重复使用，所以指向已结束存储的指针总能被发现。每个存储另有一条 `Block`：分配时的类型、对齐、数值地址（用到时才有），`Rc` 的块还有两个计数。

两种特殊的块：

- `Box` 和 `Vec` 对没有字节的值不分配内存，这时裸指针只是一个数（类型的对齐）。
- `Rc` 的值前面还有计数，所以 `Rc` 和 `Box` 的块不能互相代替。最后一个 `Rc` 结束时值被 drop，但只要还有 `Weak`，块就还在。`Rc` 的函数用计数时借用整个块，所以 `Rc::clone`、`strong_count` 等也算读了一次值，`Cell` 里的内容除外；`Weak` 的函数只借用计数。

`Box`、`Rc` 和 `Vec` 的值里存的是指向块的指针，和裸指针一样有路径和标签。所以 `from_raw` 可以得到另一种类型的所有者，只要释放时大小和对齐相符。

静态单元放 `static`、常量的引用和字符串字面量。`"abc"` 是一个引用，指向静态内存里的 `[u8; 3]`，写它是 `ub readonly`。

读写没有字节的值不需要存储，只要求地址对齐，例如 `ptr::read(8 as *const ())`。引用还要求地址不为空。

**值是树，不是字节。** 部分移出后，原来的位置留下 `VHole`，未初始化的内存也是 `VHole`。大多数程序从头到尾只用到树，证明也在树上做。

移走值以后，存储还在，只是没有初始化。裸指针可以再往里写，整个写、逐个字段写或逐个字节写都行，但写进去的值不属于原来的变量，变量结束时不会 drop 它（`Mem.unowned`）。

### 字节：需要时才算出来

程序按另一种类型看内存时，才从树算出字节，用完就丢掉。这一层在 `Memory/` 的 `Layout.lean`、`Encode.lean` 和 `Bytes.lean`：

| 定义 | 作用 |
| --- | --- |
| `layout`、`shape` | 类型的大小、对齐、字段的偏移、枚举的标记和 niche，和 rustc 1.94 相同 |
| `encode`、`decode` | 值变成字节，字节变成值 |
| `Mem.place` | 指针的目标是什么类型，在存储的第几个字节 |
| `Mem.pointer_at` | 反过来：某个偏移上某种类型的指针 |
| `Mem.bytes`、`Mem.change` | 读写一段字节，只拆开包含它的最小的一部分 |

一个字节有三种：没有初始化、一个数、某个指针的第几个字节。所以指针可以拆成字节复制，拼回来仍然知道它指向哪里、有什么权限。值以外的字节（结构体的填充、枚举当前变体没有的部分）写过以后记在 `Mem.padding` 里。移动一个值时，填充会丢掉，和 Rust 相同；移动 `MaybeUninit` 时，变体没有的那些字节也一起带走（`Val.loose`）。

### 指针

引用、`Box` 和裸指针用同一种指针：存储的编号、路径、切片的起点和长度、别名规则用的标签。例如 `x.a[2]` 是 `x` 的存储加上 `.a` 和 `[2]`。

裸指针可以移到任何地方，也可以转换成别的类型。目标正好是那个类型的一个部分时，指针就是路径；否则带一个 `View`：从第几个字节开始，看成什么类型。

枚举可能换成别的变体，所以指向枚举内容的裸指针总是带 `View`。`match` 得到的引用仍用路径，同时记下变体的名字；变体换了以后，它指向原来的那几个字节（`Mem.same_bytes`）。

读写时依次检查：能不能写、存储和边界、别名规则、对齐、值是否合法；复制内存的函数先检查对齐。顺序和 Miri 相同，所以同时违反几条时报的种类也相同。引用在创建时就要求目标合法，裸指针在读写时才要求，所以 `&raw const *p` 对悬空的 `p` 也合法。

**数值地址。** 指针转成整数时，它的存储才得到一个地址，互不重叠并且对齐。`as usize` 会公开（expose）这个指针的标签；从整数转回来的指针可以用任何一个公开过的标签。由它再得到的引用，父指针也是未知的，每次访问时重新判断可能是哪一个（`Borrows.visits`）。`addr()` 不公开，由它得到的数只能配合 `with_addr` 使用。

### 别名规则

单独的一层，照 Miri 1.94 的 Tree Borrows，在 `Memory/TreeBorrows.lean`。每个存储记着从它借出的引用，每个引用对值的每一部分有一个权限；一次访问会改变其他引用的权限，不允许的访问是 `ub alias`。Miri 对每个字节记权限，这里对路径记，只有拆开一个数或指针时才细到字节，判断的结果相同。写字节让枚举换了变体时，每个字节的权限不变，只是换到新变体的路径上。

共享引用后面只有 `Cell` 一类类型的内容可以写，旁边的字段和填充不能写。没有字节的访问不检查别名规则。

函数返回时，受保护的 `&mut` 参数写过的地方再算作写一次，所以在函数里偷偷改动它的内容也会被发现。`Drop` 的实现得到的是整个值的 `&mut`，即使要 drop 的只是其中一部分。

引用和 `Box` 每次移动、复制或传给函数，都换一个新标签（`retag`），藏在结构体、枚举和数组里的也一样；作为参数时，在函数返回之前受到保护。`Mem.aliasing := false` 可以关掉这一层，其余部分不受影响。

### 闭包和函数指针

闭包捕获的是位置，不是整个变量，规则和 rustc 1.94 相同：按字段分开，经过引用和 `Box` 时捕获后面的内容，`move` 闭包停在第一次解引用，有 `Drop` 实现的类型不拆开。所以闭包的大小、析构的顺序、借用冲突都和 rustc 一致，闭包也可以按字节复制（`Elab/Capture.lean`）。

函数指针只要不是空就是合法的值，可以存放和复制；转换和调用时才检查它是不是指向函数。通过转换过类型的函数指针调用时，每个参数和返回值必须以相同的方式传递（`Eval/Passing.lean`），否则是 `ub other`。

### 支持的 unsafe Rust

| 种类 | 内容 |
| --- | --- |
| 裸指针 | 取地址、解引用、字段、比较、任意类型之间的转换、`add`/`offset`/`wrapping_*`/`byte_*`、`offset_from`、`read`/`write` 及 `_unaligned`/`_volatile`、`copy`、`swap`、`replace`、`write_bytes`、`drop_in_place`、`align_offset` |
| 切片指针 | `from_raw_parts`、`*const [T]`、`slice_from_raw_parts`、`split_at_mut`、`align_to`、`as_chunks`、`first_chunk`、`as_flattened` |
| 地址 | `as usize` 和转回来、`addr`、`with_addr`、`map_addr`、`with_exposed_provenance`、`without_provenance`、在指针的低位存标记 |
| 换类型 | `transmute`、`transmute_copy`、`union`、`to_ne_bytes` 一类、`repr(C)`、`repr(transparent)`、`repr(packed)`、`repr(align)`、`repr(u8)` 一类 |
| 布局 | `size_of`、`align_of`、`size_of_val`、`offset_of!`、`Layout` |
| 分配 | `alloc`、`alloc_zeroed`、`realloc`、`dealloc`，释放时检查大小和对齐 |
| 手动管理 | `MaybeUninit`（单个值、数组和切片）、`ManuallyDrop`、`mem::forget`、`Box::into_raw`/`from_raw`/`leak`/`new_uninit`/`new_zeroed`、`Rc` 和 `Weak` 的 `into_raw`/`from_raw`、`Vec::from_raw_parts`/`set_len`/`spare_capacity_mut`、`NonNull` |
| 内部可变性 | `UnsafeCell`、`Cell::as_ptr`、`Cell::from_mut`、`Cell<[T]>`、`RefCell::as_ptr`，`Ref` 和 `RefMut` 的 `map`、`filter_map`、`map_split` |
| 原子类型 | `AtomicUsize` 一类、`AtomicBool`、`AtomicPtr`。只有一个线程，所以就是普通的读写 |
| 函数指针 | `fn`、`unsafe fn`、`extern "C" fn`，和裸指针、整数互相转换，转换成参数类型不同的函数指针 |
| 类型擦除 | `*mut ()` 加上知道类型的函数，`*mut dyn Fn(..)`，按字节保存任意类型的值和闭包 |
| 标准库的容器 | `Vec` 的 `drain`、`retain`、`extract_if`、`split_off`、`into_iter`，切片的 `chunks`、`windows`、`rotate_left`、`get_disjoint_mut`，`String` 和 `str` 的方法，数组的 `map`、`from_fn` 等，都照标准库用裸指针写在 `Library/rust/`，和用户的代码一样检查 |
| 静态内存 | `static mut`，取它的裸指针 |

测试里有用这些写成的 `Vec`、`Rc`、`Cell`、双向链表、小数组优化的向量、哈希表、对象池、间隙缓冲区、类型擦除的回调等。

### 未定义行为

| 输出 | 意思 |
| --- | --- |
| `ub dangling` | 存储已经结束 |
| `ub uninit` | 读没有初始化或已经移走的值 |
| `ub bounds` | 越过存储的边界 |
| `ub null` | 指针没有指向任何存储，包括由整数得到的指针在存储结束以后 |
| `ub align` | 地址没有对齐 |
| `ub alias` | 违反别名规则 |
| `ub readonly` | 写常量或不可变的静态变量 |
| `ub free` | 释放两次、释放的不是一整块堆内存，或者大小、对齐不对 |
| `ub invalid` | 类型不允许的值，例如 `bool` 是 2 |
| `ub other` | 违反函数的其他条件，例如 `copy_nonoverlapping` 的两段重叠、执行到 `unreachable_unchecked`、调用的函数指针参数不相容 |

`stuck` 表示语义没有定义这种情况，不说明程序有错。

生命周期不在内存模型里：标注和借用检查属于 `borrow` 阶段，运行时只有存储是否结束和别名规则。

### 已知的限制

都和 Miri 对照过。

Lean 更严格，可能误报未定义行为：

| 写法 | Miri | Lean | 原因 |
| --- | --- | --- | --- |
| 值移走以后，用裸指针再读原来的位置 | 能读到 | `ub uninit` | 移动留下 `VHole`，“移走后不能再读”的证明靠它。Rust 没有定下来这是否合法，MIR 的文档对 `Operand::Move` 保留了这种可能 |
| 用裸指针读 `Rc` 的计数（在值的前面） | 能读到 | `ub bounds` | 计数不存成字节 |
| 把一个整数的字节直接当作引用读出来，而目标没有字节 | 能运行 | `ub null` | 内存里的引用总是指向某个存储；先转成裸指针再取引用没有这个问题 |
| 引用只剩一个数（例如被改掉一个字节），它放在 `ManuallyDrop` 里，或者被 `move` 闭包捕获，但没有使用 | 能运行 | `ub null` | 同上。Miri 在这两处不检查引用的目标在不在 |
| 由整数得到的指针，访问的各个字节来自不同的公开指针 | 能运行 | `ub alias` | Lean 要求有一个公开指针允许整次访问。Miri 逐个字节判断，它的文档说明这样会漏报 |
| 闭包里的 `match` 用到元组的几个部分，又漏掉一个，漏掉的部分在外面继续使用 | 能运行 | `ub uninit` | 这时捕获整个元组；`let` 和只用到一个部分的 `match` 没有这个问题 |

Lean 更宽松，会漏报：

| 写法 | Miri | Lean | 原因 |
| --- | --- | --- | --- |
| 结束时还有没释放的内存 | 报告泄漏 | 只在结果后面写 `, leaks` | 泄漏在 Rust 里不是未定义行为 |

不能运行：

| 写法 | Lean | 原因 |
| --- | --- | --- |
| 把 `Vec` 当作三个字读 | `stuck` | 字段的顺序没有保证，也没有定义；整个复制可以 |
| 最后一个字段没有大小的结构体，例如 `struct S { n: u8, tail: [u8] }` | 拒绝 | 没有做 |
| 用户定义的 trait 的 `dyn Trait` | 拒绝 | 指针里没有虚表；`dyn Fn` 一类可以用 |
| 很大的数组，例如 `[(); usize::MAX]` | 超时 | 数组是一个一个元素存的 |
| 线程、内联汇编、外部函数 | 拒绝 | 没有做 |

## 已证明的性质

在 `RustLight/Proofs/`，没有 `sorry`，只用到 Lean 的三条标准公理：

- `dead_access`：对已结束的存储，不论看成什么类型，读、写、移动都得到 `dangling`（由整数得到的指针是 `null`）。
- `peek_write`、`write_entry`：写入的值能读回，其他存储不变。
- `read_after_move`：移走之后不能再读；`scalar_after_move`：对数、引用和 `Box` 无条件成立。
- `decode_encode_int`：整数写成字节再按同一类型读，不变；`read_pointer_same`：指针也一样，包括它的标签。
- `splice_same`、`splice_other`、`write_bytes_entry`：写一段字节只改变那一段。
- `alloc_slot_entry`、`retire_slot_entry`：分配得到新的槽，不改变别的；结束一个槽只影响它自己。
- `all_grow`、`dangling_forever`：**任何**表达式的求值，包括函数调用、闭包、用户定义的 `Drop` 和标准库函数，都不会让已经结束的存储恢复。所以悬空指针不论隔多久再用都能发现。
- `write_disables`、`disabled_forever`、`frozen_no_write` 等：别名规则的权限。别人写过之后，引用失去权限，并且不会恢复；共享引用不能写。
- `access_any_isSome`：由整数得到的指针能访问，当且仅当某个公开过的指针能访问。
- `visited_one`：引用的来源都已知时，处理“来源未知”的算法和普通的规则结果相同。
- `access_from_forget`：没有人再用的标签可以删去，其他访问的结果不变。循环靠这一点清理标签，否则会越来越慢。

## 测试

需要 Python 3 和 rustc 1.94.0，在仓库根目录运行；`random_alias.py`、`random_memory.py` 和更新缓存时的 `memory.py` 还需要 Miri。rustc 一侧都用 edition 2024，打开溢出检查。

| 命令 | 内容 |
| --- | --- |
| `python3 tests-lean/check.py` | 固定的测试，见下 |
| `python3 tests-lean/random_test.py [个数 [种子]]` | 随机生成的函数，和 rustc 比较结果 |
| `python3 tests-lean/random_alias.py [个数 [种子]]` | 随机生成的 unsafe 程序，和 Miri 比较返回值或未定义行为的种类 |
| `python3 tests-lean/random_memory.py [个数 [种子]]` | 随机生成的 unsafe 程序，类型、布局、所有者和标准库函数更多，和 Miri 比较 |
| `python3 tests-lean/random_borrow.py [个数 [种子]]` | 随机生成的安全程序，大约一半违反借用规则；和 rustc 比较是否接受、错误码和返回值 |
| `python3 tests-lean/coverage.py [编号...] [-v]` | 覆盖表的 212 个特性，结果写到 [STATUS.md](../tests-lean/coverage/STATUS.md) |
| `python3 tests-lean/memory.py [文件名前缀...] [-v]` | 内存模型的 3300 多个用例，结果写到 [STATUS.md](../tests-lean/memory/STATUS.md) |

`check.py` 检查：

- 从 Rust 源码运行的函数，返回值和 panic 的原因要和 rustc 相同，并且分配的内存全部释放。
- `experiments/differential/elaboration` 的 139 个用例，检查器的判断要和那里记录的相同。
- 29 个 rustc 会拒绝的程序，要在运行前拒绝或在运行时发现。
- 40,860 条整数运算，覆盖 12 种整数类型在边界附近的值。

`tests-lean/coverage/` 里每个特性至少有一个 Rust 源文件，可以超出目前支持的范围。文件开头的注释写明特性的编号，以及 rustc 应当报的错误或退出码。

`tests-lean/memory/` 按主题分组，文件名的结尾说明应有的结果：

- `X.rs`：正常运行，结果和 rustc、Miri 相同。
- `X__ub.rs`：rustc 接受，Miri 报告未定义行为，每个用例写明种类。
- `X__rejected.rs`：rustc 拒绝，每个用例写明错误码。
