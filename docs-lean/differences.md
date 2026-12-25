# Lean 版本和 Isabelle 版本的不同之处

供讨论用。Lean 版本在 `theories-lean/`，测试在 `tests-lean/`；Isabelle 版本指 `theories/` 里的 frontend、elab 和 semantics。

两边的结构现在相同：一棵语法树，检查之后直接在上面求值。Lean 原来还有第二棵树（core AST）和翻译到它的一层，已经去掉。

第 1 部分是需要决定的，其余各部分是说明。编号固定，讨论时可以直接引用；A3、A6、A7、B1、B2、B3、B4、B7、B8、B9 在 Lean 里已经解决，保留编号，说明是怎么解决的。

依据分三种：

- rustc 的结果都用 1.94.0、edition 2024 实际编译或运行过，未定义行为用 Miri（`-Zmiri-tree-borrows`）确认。
- Lean 的结果都实际运行过。
- Isabelle 的结果是读定义得出的，**没有在 Isabelle 里运行**。每条写了定义的位置，请核对。

## 1. 需要讨论的

### 1.1 两边结果不同

| 编号 | 问题 | rustc | Isabelle | Lean |
| --- | --- | --- | --- | --- |
| A1 | or 模式带守卫，守卫不成立时要不要试下一个分支 | 试 | 不试 | 试 |
| A2 | `let` 里哪些临时值延长到变量的作用域 | 见下 | 比 rustc 少 | 同 rustc |
| A3 | `&5` 这样的常量引用能活多久 | 一直 | 到语句结束 | 一直 |
| A4 | 闭包里 `match` 外面的变量，按引用还是按值捕获 | 看模式 | 按值 | 看模式 |
| A5 | 把字段里可以复制的函数当操作数使用 | 复制 | 移走 | 复制 |
| A6 | 对 `Rc` 的内容取 `&mut` | 拒绝 | 能运行 | 拒绝 |
| A7 | 借用部分移走的值 | 拒绝 | 能运行 | 拒绝 |
| B1 | 把 `r: &mut T` 传给函数两次 | 接受 | 第二次卡住 | 接受 |
| B2 | 对不可变变量取 `&mut` | E0596 | 接受 | E0596 |
| B3 | 同时存在的借用互相冲突 | E0499、E0502、E0503 | 不检查 | 同 rustc |
| B4 | 从引用里移走值 | E0507 | 接受 | E0507 |
| B7 | 使用移走的值、没有初始化的变量、已经结束的变量 | E0382、E0381、E0597 等 | 运行时卡住 | 同 rustc |
| B8 | or 模式里变量的类型还没推断出来 | 接受 | 拒绝 | 接受 |
| B9 | `true \|\| panic!()` | 接受 | 拒绝 | 接受 |

**A1. or 模式带守卫。**

```rust
match (1u8, 2u8) { (x, _) | (_, x) if x == 2 => x, _ => 0 }   // rustc: 2
```

第一个分支得 `x = 1`，守卫不成立，rustc 接着试第二个分支。Isabelle 的 `first_plan`（`RL_Semantics.thy:28`）只取第一个匹配的分支，`eval_arms_step`（第 214 行）在守卫不成立时直接去下一臂，所以应得 0。Lean 按 rustc：每个分支各试一次（`pat_alternatives`）。

建议：改 Isabelle。

**A2. 临时值的延长。**

```rust
let a = [&Box::new(3)];                             // 数组
let p = P(&Box::new(4));                            // 元组结构体、枚举变体
let b = { &Box::new(6) };                           // 块的最后一个表达式
let c = if t { &Box::new(7) } else { &Box::new(8) };  // if 和 match 的分支
```

rustc 接受这四种，临时值和变量活得一样久。Isabelle 的 `extends_borrow`（`RL_Semantics.thy:181`）只列了 `&`、元组、带名字字段的结构体和类型转换，这四种的临时值在 `let` 结束时就 drop，之后读取会卡住。Lean 都延长（测试 `090_scope_end_drop__temporaries_*.rs`）。

做法也不同。Isabelle 在运行时从结果里找出还被引用的槽（`let_temps`、`backs_borrow`）；Lean 按语法决定（求值时的参数 `ext`），和 rustc 的规则一致。

建议：在 `extends_borrow` 里补上这几种。

**A3. 对常量的引用。**

```rust
fn id(r: &i32) -> &i32 { r }
fn five() -> &'static i32 { &5 }
let r = id(&5); *r     // 甲：rustc 得 5
*five()                // 乙：rustc 得 5
```

rustc 把 `&5` 放进静态内存（rvalue static promotion）。Isabelle 把它当作普通临时值，甲、乙都会卡住。Lean 有第三种存储：静态单元，从不结束，常量的引用和 `static` 都放在那里。

建议：给 `RL_Store` 加静态单元。改动不大：`address` 多一种，它的状态从不变成 `Dead`。

**A4. 闭包对 `match` 的捕获。**

```rust
let g = || match b { O::S(_) => 1, O::N => 0 };
g();
match b { .. }         // rustc 接受：g 只借用了 b
```

Isabelle 的 `capture_uses`（`RL_Execute.thy:54`）没有单独处理 `match`，`b` 作为不可复制的变量被当成移走，之后再用 `b` 会卡住。Lean 看模式绑定了什么：没有按值绑定就只借用。

另外，写入 `*r`（`r: &mut i32`）时，Isabelle 对 `r` 记的是共享捕获，Lean 记的是可变捕获。没有别名检查时结果相同；Lean 有别名检查，要求这样记。

**A5. 可以复制的函数。**

```rust
let t = (add_one, 1); let u = (t.0, t.0); (u.0)(1) + (u.1)(2)
```

rustc 里函数项可以复制。Isabelle 有两个取值的操作：`transfer` 会检查函数能不能复制，用于变量和 `let g = t.0` 这样的语句；`read_or_move` 不检查，用于作为操作数的字段和 `*r`，以及带模式的绑定。`copy_ty` 对函数类型总是 `False`（`RL_Values.thy:35`），所以上面第二次取 `t.0` 会卡住。Lean 在所有位置都先检查函数能不能复制。

建议：把 `read_or_move` 换成 `transfer`。

**A6. 对 `Rc` 的内容取 `&mut`。** `let r = &mut *rc; *r = 2;` rustc 报 E0596。Isabelle 能运行并写入，因为 `writable_root` 只要求单元还在（`RL_Store.thy:68`）。

**A7. 借用部分移走的值。** `let a = p.0; let r = &p;` rustc 报 E0382。Isabelle 的 `EBorrow` 不看值是否完整（`RL_Semantics.thy:138`），能取得引用。Lean 由借用检查拒绝。

**B1. 隐式再借用。** 这一条最值得处理，因为没有它，常见的正确程序跑不了：

```rust
fn add(r: &mut i32) { *r += 1; }
let r = &mut x; add(r); add(r);    // Isabelle 在第二次 add(r) 卡住
```

rustc 把 `add(r)` 当作 `add(&mut *r)`。Lean 的检查器在需要 `&mut T` 的地方写出这个再借用，同时写出 `&mut T` 到 `&T`、`&Box<T>` 到 `&T`、引用到裸指针的转换。求值器不用改。

建议：Isabelle 的 `elaborate` 照做。

**B2、B3、B4、B7** 在 Lean 里都由借用检查在运行前拒绝，见第 3 部分。Isabelle 要不要加，取决于目标：如果只考虑 rustc 接受的程序，可以不加。

**B8.** `match (1, 5) { (0, x) | (x, 5) => x, _ => 9 }` 里两个 `x` 都是 `i32`，但检查时还只是两个不同的类型变量。Isabelle 直接比较（`RL_Typing.thy:611`），没有合一；写成 `1u8, 5u8` 就能通过。建议：合一。

**B9.** `panic!()` 的类型是 `!`，Isabelle 不把它转换成 `bool`。建议：在需要一个类型的地方允许 `!`。

### 1.2 两边相同，但和 rustc 不同

| 编号 | 问题 | rustc | 两边 |
| --- | --- | --- | --- |
| B5 | 访问模块的私有函数、结构体的私有字段 | E0603、E0616 | 接受 |
| B6 | `match` 没有覆盖所有值 | E0004 | 运行到缺少的情况才卡住 |

## 2. 结果相同，做法不同

### 2.1 语义

1. **检查的时机。** Isabelle 每次调用函数时检查那个实例的函数体（`prepare_call`）。Lean 在运行前从入口函数开始收集全部实例，各检查一次，和 rustc 相同。
2. **panic 的原因。** Isabelle 只有 `ResPanic`。Lean 保留原因（溢出、除以零、越界、`panic!` 的文字等），测试时和 rustc 的信息逐条比较。
3. **卡住的原因。** Isabelle 只有 `ResStuck`。Lean 区分未定义行为的种类（悬空、未初始化、越界、别名等）和“语义没有定义”。
4. **panic 时的清理。** Isabelle 在 panic 后不再处理内存（`RL_Cleanup.scoped`）。Lean 照常结束经过的作用域并 drop，和 rustc 的展开（unwinding）相同；有用户定义的 `Drop` 时能看出区别。
5. **超出范围的整数字面量，例如 `256u8`。** 两边的检查器都拒绝。只有跳过检查、直接执行时才不同：Isabelle 的 `literal_val` 给 panic，Lean 卡住。
6. **字符串和字节串。** 两边都作为值。取一个字节时，Isabelle 复制到新的临时槽，Lean 直接读值的一部分。
7. **结构体字段的顺序。** Isabelle 按写的顺序存，Lean 按声明的顺序存，因为 drop 按声明的顺序。
8. **作用域结束。** Isabelle 先 drop 全部的值，再统一结束各个槽。Lean 从后往前逐个 drop 并结束，这样 `Drop` 实现里访问到已结束的变量会被发现。
9. **drop 的位置。** Isabelle 的 `release` 作用于取出来的值。Lean 就地 drop，因为用户的 `drop(&mut self)` 需要一个位置。
10. **内存的表示。** 两个序列在 Isabelle 里是列表，在 Lean 里是数组。

### 2.2 前端和检查器

`RustLight/Surface`、`Frontend`、`Elab` 逐个定义对应 `theories/syntax`、`theories/frontend` 和 `theories/elab`。除了第 3 部分的新特性，只有这些不同：

1. **失败时有说明。** Isabelle 返回 `None`；Lean 的名字解析和类型检查返回一句原因。
2. **编号。** Isabelle 用 64 位字；Lean 用自然数。
3. **记号的拼写**存成 Lean 的 `String`；注释的文字不保留。
4. **fuel** 用自己写的大小函数计算，不用 Isabelle 自动生成的 `size`。
5. **`certify_surface`** 是返回布尔值的测试，不是定理。
6. **没有移植**的证明和工具：解析和打印的往返定理、`elaborate_sound`、类型规则的归纳定义、`RL_Elab_Print`、`Rust_Import` 命令。读入目录的规则和 `Rust_Import` 相同，由命令行程序 `rustlight` 实现。

检查方法：解析和打印与导出的 Isabelle 版本比较过 34,070 个输入，没有差别。类型检查和名字解析用 `experiments/elab_diff_test` 的 94 + 45 个用例，判断全部相同。

## 3. Lean 多出来的

Isabelle 没有这些。语法树里新增的构造子都标了 *Lean only*。

### 3.1 内存模型

1. **静态单元**：`static`、`static mut`、对常量的引用。静态变量在第一次用到时初始化，从不 drop。
2. **切片**：指针可以指向数组的一段。
3. **裸指针**：`VPtr` 和引用用同一种指针；`VAddr` 只有数值，例如空指针。支持取地址、解引用、数组内移动、比较、转换。
4. **未初始化的内存**：`MaybeUninit`、`alloc`，用原有的 `VHole` 表示，可以按字段逐个写入。
5. **`Drop`**：先调用用户的实现，再按顺序 drop 各个部分；panic 时继续清理。
6. **标准库的类型**：`Cell`、`UnsafeCell`、`RefCell`（运行时的借用计数）、`ManuallyDrop`、`NonNull`、`Weak`、`Vec`。
7. **别名规则**：Tree Borrows，是单独的一层（`Borrows.lean`），可以关掉。引用和 `Box` 每次移动都换标签，作为参数时受保护，和 Miri 相同。给 Isabelle 加上时，要给指针加标签，内存里加一张表，每次访问前查表。

没有做：按字节的表示。所以 `transmute` 和换类型读取只在能直接换算时有结果，指针没有数值地址，`size_of` 也没有。

### 3.2 前端

1. **`unsafe`**：块、函数、`unsafe impl`；需要 `unsafe` 的操作写在外面时报 E0133。
2. **方法**：`self`、`&self`、`&mut self`，固有实现、trait 的实现、默认方法。检查之后是普通的函数调用，接收者写成第一个参数。
3. **标准库**：一部分是解释器知道的函数（`Elab/Library.lean` 里的签名），其余用 Rust 写成（`Elab/Prelude.lean`），例如 `Option`、`Result`、`Vec::push`，和用户的代码一样检查和运行。
4. **循环和跳转**：`for`（范围、数组、切片、`Vec`）、`while let`、`let else`、标签、`break` 带值。
5. **数组、切片、结构体**：`[v; N]`、范围作下标、切片模式、`..e` 更新、解构赋值。
6. **`char`、`String`、`str`**：创建、长度、取字节、切片、追加、复制。
7. **闭包作参数**：约束 `F: Fn/FnMut/FnOnce(A) -> B`，也可以传 `&f` 和 `&mut f`。
8. **`Deref` 和 `DerefMut`** 的用户实现：`*x`、字段、方法和隐式转换都会用到。

### 3.3 借用检查

在 `RustLight/Borrow/`，按函数实例检查，方法和 rustc 的 NLL 相同：把函数体变成控制流图，算出初始化和移动、每个引用的生命周期（区域）、每一点上有效的借用。能不能写（E0594、E0596）也在这里判断。原则是宁可漏报也不误报。用随机生成的安全程序和 rustc 比较（`random_borrow.py`，一万个程序），接受与否和返回值都相同；第一个错误的错误码有 5 个不同，都是一个函数里有多个错误、先后不一样。已知的漏报列在 `Borrow/Check.lean` 的开头。

它和运行时的检查互相独立。用 `--no-borrow-check` 跳过它，不合法的程序多半会在运行时出错：

| 程序 | 借用检查 | 跳过检查后运行 |
| --- | --- | --- |
| 返回局部变量的引用 | E0515 | `ub dangling` |
| 引用比变量活得久 | E0597 | `ub dangling` |
| 两个 `&mut` 交替使用 | E0499 | `ub alias` |
| 使用移走的值 | E0382 | `ub uninit` |

反过来不成立：借用检查看所有的路径，运行时只看走到的那一条。

## 4. 两边都不支持的写法

由覆盖表的测试得出，完整的列表见 [STATUS.md](../tests-lean/coverage/STATUS.md)。这里只按种类列出；遇到时在运行前拒绝（`parse` 或 `type`），不会给出错误的结果。

| 种类 | 不支持的 |
| --- | --- |
| 类型 | `f32`/`f64`、`union`、函数指针 `fn(..)`、`impl Trait`、`Fn` 以外的 `dyn Trait`、常量泛型 |
| trait | 关联常量、trait 里的关联类型、带类型参数的 trait、运算符重载、`Debug`/`Default`/`Ord` 等的派生 |
| 语法 | `ref` 模式、`(a, .., b)`、`?`、字符和字符串作模式、枚举的判别值、变体和字段上的属性 |
| 比较 | 字符串、结构体、元组和数组的 `==` |
| 标准库 | `map`、`collect` 等迭代器方法（`for` 可以用于范围、数组、切片和 `Vec`）、`wrapping_add` 等整数方法、`HashMap` 等其他集合、输入输出、格式化、`size_of` |
| 其他 | 宏的定义、条件编译、外部 crate、线程、原子操作、`async`、FFI、内联汇编 |

还有几处 rustc 拒绝而两边都接受的：访问私有的函数和字段（B5）、没有覆盖所有值的 `match`（B6）、`static` 的类型不是 `Sync`。Lean 还会接受会修改捕获的闭包传给 `F: Fn`（E0525）。

已知有几种正确的写法在 Lean 里不能通过：

- 类型检查拒绝：用 trait 的路径调用 `Deref::deref(&x)`；约束 `T: Deref`；数组或 `vec!` 的第一个元素是 `&&mut T`，后面的是 `&T`（rustc 会把第一个也转换成 `&T`）。
- 运行时误报 `ub uninit`：闭包里的模式只移走变量的一部分，例如 `let (x, _) = p`，Lean 却捕获了整个变量，之后再用其余部分就出错。
