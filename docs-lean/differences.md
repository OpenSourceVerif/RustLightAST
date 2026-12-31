# Lean 版本和 Isabelle 版本的不同之处

供讨论用。Lean 版本在 `theories-lean/`，测试在 `tests-lean/`；Isabelle 版本指 `theories/` 里的 frontend、elab 和 semantics，对照的是 `rustlight-theories` 分支的 8728c83。

两边的结构相同：一棵语法树，检查之后直接在上面求值。

第 1 部分是需要决定的，其余各部分是说明。编号固定，讨论时可以直接引用。A5 两边已经一致；B1 在 Isabelle 里也基本解决了，只剩几种少见的转换；这两条保留编号。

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
| A5 | 把字段里可以复制的函数当操作数使用 | 复制 | 复制（已改） | 复制 |
| A6 | 对 `Rc` 的内容取 `&mut` | 拒绝 | 能取，写入时卡住 | 拒绝 |
| A7 | 借用部分移走的值 | 拒绝 | 能运行 | 拒绝 |
| B1 | 把 `r: &mut T` 传给函数两次 | 接受 | 接受（已改） | 接受 |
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

第一个分支得 `x = 1`，守卫不成立，rustc 接着试第二个分支。Isabelle 的 `first_plan`（`RL_Basic.thy:20`）只取第一个匹配的分支，`eval_arms_step`（第 135 行）在守卫不成立时直接去下一臂，所以应得 0。Lean 按 rustc：每个分支各试一次（`pat_alternatives`）。

建议：改 Isabelle。

**A2. 临时值的延长。**

```rust
let a = [&Box::new(3)];                             // 数组
let p = P(&Box::new(4));                            // 元组结构体、枚举变体
let b = { &Box::new(6) };                           // 块的最后一个表达式
let c = if t { &Box::new(7) } else { &Box::new(8) };  // if 和 match 的分支
```

rustc 接受这四种，临时值和变量活得一样久。Isabelle 的 `extends_borrow`（`RL_Basic.thy:109`）只列了 `&`、元组、带名字字段的结构体和类型转换，这四种的临时值在 `let` 结束时就 drop，之后读取会卡住。Lean 都延长（测试 `090_scope_end_drop__temporaries_*.rs`）。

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

Isabelle 的 `capture_uses`（`RL_Closure.thy:40`）没有单独处理 `match`，`b` 作为不可复制的变量被当成移走，之后再用 `b` 会卡住。Lean 看模式绑定了什么：没有按值绑定就只借用。

捕获的范围也不同。Isabelle 的 `capture_paths` 按字段分开，但不经过解引用：用到 `(*r).x` 就捕获整个 `r`。Lean 照 rustc 1.94 的规则（`Elab/Capture.lean`），引用和 `Box` 后面的位置也分开捕获，`move` 闭包停在第一次解引用，有 `Drop` 实现的类型不拆开。没有别名检查时两种做法结果相同，但闭包的大小和析构的时间可能不同。

另外，写入 `*r`（`r: &mut i32`）时，Isabelle 对 `r` 记的是共享捕获，Lean 记的是可变捕获。没有别名检查时结果相同；Lean 有别名检查，要求这样记。

**A5. 可以复制的函数。**

```rust
let t = (add_one, 1); let u = (t.0, t.0); (u.0)(1) + (u.1)(2)
```

rustc 里函数项可以复制。Isabelle 原来在字段、解引用和带模式的绑定这几处用 `read_or_move`，它不检查函数能不能复制，所以第二次取 `t.0` 会卡住。现在这几处都用 `transfer`（`RL_Ownership.thy:12`），和 Lean 相同。

**A6. 对 `Rc` 的内容取 `&mut`。** `let r = &mut *rc; *r = 2;` rustc 报 E0596。Isabelle 的 `EBorrow` 仍然能取得这个引用，但 `writable_root` 现在要求堆单元不是 `Rc` 的（`RL_Store.thy:92`），所以写入会卡住，不会再改掉共享的值。

**A7. 借用部分移走的值。** `let a = p.0; let r = &p;` rustc 报 E0382。Isabelle 的 `EBorrow` 不看值是否完整（`RL_Semantics.thy:103`），能取得引用。Lean 由借用检查拒绝。

**B1. 隐式再借用。**

```rust
fn add(r: &mut i32) { *r += 1; }
let r = &mut x; add(r); add(r);
```

rustc 把 `add(r)` 当作 `add(&mut *r)`。Isabelle 现在也由检查器写出这个再借用（`instance_local`，`RL_Check_Instance.thy:81`），用于类型是 `&mut T` 的局部变量，包括 `&mut T` 到 `&T`。Lean 对任何表达式都写，还有 `&Box<T>` 到 `&T`、引用到裸指针等转换，这些 Isabelle 没有。

**B2、B3、B4、B7** 在 Lean 里都由借用检查在运行前拒绝，见第 3 部分。Isabelle 要不要加，取决于目标：如果只考虑 rustc 接受的程序，可以不加。

**B8.** `match (1, 5) { (0, x) | (x, 5) => x, _ => 9 }` 里两个 `x` 都是 `i32`，但检查时还只是两个不同的类型变量。Isabelle 直接比较（`RL_Typing.thy:642`），没有合一；写成 `1u8, 5u8` 就能通过。建议：合一。

**B9.** `panic!()` 的类型是 `!`，Isabelle 不把它转换成 `bool`。建议：在需要一个类型的地方允许 `!`。

### 1.2 两边相同，但和 rustc 不同

| 编号 | 问题 | rustc | 两边 |
| --- | --- | --- | --- |
| B5 | 访问模块的私有函数、结构体的私有字段 | E0603、E0616 | 接受 |
| B6 | `match` 没有覆盖所有值 | E0004 | 运行到缺少的情况才卡住 |

## 2. 结果相同，做法不同

### 2.1 语义

1. **检查的时机。** Isabelle 每次调用函数时检查那个实例的函数体（`RL_Generic.prepare_call`）；如果整个 crate 已经检查过（`bodies_elaborated`），就直接用检查好的函数体。Lean 在运行前从入口函数开始收集全部实例，各检查一次，和 rustc 相同。
2. **panic 的原因。** Isabelle 只有 `ResPanic`。Lean 保留原因（溢出、除以零、越界、`panic!` 的文字等），测试时和 rustc 的信息逐条比较。
3. **卡住的原因。** Isabelle 只有 `ResStuck`。Lean 区分未定义行为的种类（悬空、未初始化、越界、别名等）和“语义没有定义”。
4. **panic 时的清理。** Isabelle 在 panic 时会 drop 已经求出来的操作数（`protect_operand`），但不结束作用域（`RL_Cleanup.scoped`），所以变量不会 drop。Lean 照常结束经过的作用域并 drop，和 rustc 的展开（unwinding）相同；有用户定义的 `Drop` 时能看出区别。
5. **超出范围的整数字面量，例如 `256u8`。** 两边的检查器都拒绝。只有跳过检查、直接执行时才不同：Isabelle 的 `literal_val` 给 panic，Lean 卡住。
6. **字符串和字节串。** Isabelle 里是值（`VStr`），取一个字节时复制到新的临时槽。Lean 里和 rustc 相同，是引用，指向静态内存里的 `[u8; N]`，所以可以取它的裸指针。
7. **结构体字段的顺序。** Isabelle 按写的顺序存，Lean 按声明的顺序存，因为 drop 按声明的顺序。
8. **作用域结束。** Isabelle 先 drop 全部的值，再统一结束各个槽。Lean 从后往前逐个 drop 并结束，这样 `Drop` 实现里访问到已结束的变量会被发现。
9. **drop 的位置。** Isabelle 的 `release` 作用于取出来的值。Lean 就地 drop，因为用户的 `drop(&mut self)` 需要一个位置。
10. **内存的表示。** 两个序列在 Isabelle 里是列表，在 Lean 里是数组。Isabelle 给栈和堆各用一种单元（`stack_slot`、`heap_cell`），Lean 的三种存储共用 `SlotState`。`Rc` 的计数两边都和值放在一起：Isabelle 是 `RcValue n v`，Lean 在这块内存的 `Block.counts` 里，多一个 `Weak` 的计数。

### 2.2 前端和检查器

`RustLight/Syntax`、`Frontend`、`Elab`、`WholeCrate` 逐个定义对应 `theories/syntax`、`theories/frontend` 和 `theories/elab`。除了第 3 部分的新特性，只有这些不同：

1. **失败时有说明。** Isabelle 返回 `None`；Lean 的名字解析和类型检查返回一句原因。
2. **编号。** Isabelle 用 64 位字；Lean 用自然数。
3. **记号的拼写**存成 Lean 的 `String`；注释的文字不保留。
4. **fuel** 用自己写的大小函数计算，不用 Isabelle 自动生成的 `size`。
5. **`certify_surface`** 是返回布尔值的测试（`same_source`），不是定理。
6. **没有移植**的证明和工具：解析和打印的往返定理、`theories/tv`、`elaborate_sound`、类型规则的归纳定义、`RL_Elab_Print`、`Rust_Import` 命令、`select_entries`（由 `Program/Collect.lean` 收集函数实例代替）。读入目录的规则和 `Rust_Import` 相同，由命令行程序 `rustlight` 实现。

检查方法：解析和打印与 Isabelle 上一版导出的程序比较过 34,070 个输入，没有差别；这一版的还没有重新比较。类型检查和名字解析用 `experiments/differential/elaboration` 的 94 + 45 个用例，判断全部相同。

### 2.3 Isabelle 有而 Lean 没有的

都来自 Isabelle 版本最近的更新。

| 内容 | Isabelle | Lean |
| --- | --- | --- |
| 大整数 `num_bigint` | `TyBigInt`、`VBigInt`，以及包装类型 `Rust_Source_BigInt` 的运算（`RL_Numbers.thy`） | 语法树里有 `TyBigInt`，用到时拒绝 |
| 带类型参数的 trait，例如 `impl From<A> for B` | 能解析；检查器只用没有类型参数的 trait | 不能解析 |
| 泛型函数的定义 | 只按写出来的约束检查一次（`check_definitions`） | 每个实例检查一次。检查时类型参数是不透明的，但少写 `T: Copy` 这一类约束时，看的是实际的类型 |
| `assert!` 语句 | 作为记号树保留（`SMacro`），不展开，检查器拒绝 | 解析时展开成 `if !c { panic!(..) }` |
| 用户的宏 | `macro_rules!` 和 `m!(..);` 都作为记号树保留，不展开 | 相同（`IMacro`）；只要调用了用户的宏，整个文件就不能运行 |
| 模式里的类型参数，例如 `Choice::<_, B>::First(a)` | 被匹配的值类型已知时，解析时去掉 | 保留到类型推断（`PTyped`），和值的类型合一 |
| `panic!("{}", x)` | 解析时换成 `panic_any(x.to_string())`；只能执行用 `String::new` 和 `push` 得到的文字 | 同样换掉；`to_string` 支持整数、`bool`、`char`、`str`、`String` |

## 3. Lean 多出来的

Isabelle 没有这些。语法树里新增的构造子都标了 *Lean only*。

### 3.1 内存模型

1. **静态单元**：`static`、`static mut`、对常量的引用。静态变量在第一次用到时初始化，从不 drop。
2. **切片**：指针可以指向数组的一段。`Box`、`Rc` 和 `Vec` 的值里也是这样的指针，所以可以拆成裸指针再装回来，也可以换成别的类型。
3. **裸指针**：`VPtr` 和引用用同一种指针；`VAddr` 只有数值，例如空指针。支持取地址、解引用、移动、比较、任意类型之间的转换。指针在 `match` 进入枚举时记下变体的名字，因为 unsafe 代码可以换掉变体。
4. **未初始化的内存**：`MaybeUninit`、`alloc`，用原有的 `VHole` 表示，可以按字段或按字节逐个写入。值移走以后的位置也一样，但写进去的值不属于原来的变量，不会被 drop。
5. **`Drop`**：先调用用户的实现，再按顺序 drop 各个部分；panic 时继续清理。
6. **标准库的类型**：`Cell`、`UnsafeCell`、`RefCell`（运行时的借用计数；`Ref` 和 `RefMut` 可以只指向其中一部分）、`OnceCell`、`ManuallyDrop`、`NonNull`、`Weak`、`Vec`。
7. **别名规则**：Tree Borrows，是单独的一层（`Memory/TreeBorrows.lean`），可以关掉。引用和 `Box` 每次移动都换标签，作为参数时受保护，和 Miri 相同。给 Isabelle 加上时，要给指针加标签，内存里加一张表，每次访问前查表。
8. **布局**（`Memory/Layout.lean`）：大小、对齐、字段的偏移、枚举的标记和 niche，和 rustc 1.94 的 64 位目标相同。`size_of`、`offset_of!`、`Layout` 由它得出。
9. **字节**（`Memory/Encode.lean`、`Memory/Bytes.lean`）：内存里仍然存树。程序换一种类型看内存时，才从树算出字节，读完或写完就变回树。`transmute`、换类型读写、`union`、按字节复制都用它。值以外的字节另记在一张表里（`Mem.padding`）。
10. **数值地址**：指针转成整数时，存储才得到地址。从整数转回来的指针可以用任何一个公开过的标签，由它得到的引用也一样，和 Miri 相同。
11. **原子类型**：`std::sync::atomic`。只有一个线程，原子操作就是普通的读写。
12. **对齐**：地址没有对齐的访问和引用是 `ub align`；`alloc` 和 `dealloc` 检查大小和对齐。
13. **函数指针**：值可以是任何非空的地址，转换和调用时才检查是不是函数。通过转换过类型的函数指针调用时，按 Rust 的 ABI 规则检查参数和返回值能不能这样传（`Eval/Passing.lean`）。
14. **标准库函数的前提**：例如 `from_raw_parts` 的长度、`copy_nonoverlapping` 不重叠、`unreachable_unchecked`，不满足时是 `ub other`。

Isabelle 如果要支持 unsafe Rust，可以按同样的办法做：树和原有的证明不动，在旁边加布局、`encode`、`decode` 和“路径与偏移互相换算”这几个函数。第 8 到 10 条在 Lean 里约 1,450 行。

### 3.2 前端

1. **`unsafe`**：块、函数、`unsafe trait` 和 `unsafe impl`（E0199、E0200）；需要 `unsafe` 的操作写在外面时报 E0133。
2. **方法**：`self`、`&self`、`&mut self`，固有实现、trait 的实现、默认方法。检查之后是普通的函数调用，接收者写成第一个参数。
3. **标准库**：一部分是解释器知道的函数（`Library/Signatures.lean` 里的签名），其余用 Rust 写成（`Library/rust/`），例如 `Option`、`Result`、`Vec::push`，和用户的代码一样检查和运行。
4. **循环和跳转**：`for`（范围、数组、切片、`Vec`）、`while let`、`let else`、标签、`break` 带值。
5. **数组、切片、结构体**：`[v; N]`、范围作下标、切片模式、`..e` 更新、解构赋值。
6. **`char`、`String`、`str`**：创建、长度、取字节、切片、追加、复制。
7. **闭包作参数**：约束 `F: Fn/FnMut/FnOnce(A) -> B`，也可以传 `&f`、`&mut f` 和 `Box<dyn Fn..>`，trait 的方法也可以这样写。参数的类型 `impl B` 当作一个没有名字的类型参数。闭包要求的调用方式比约束多时报 E0525、E0594、E0596 或 E0507。
8. **`Deref` 和 `DerefMut`** 的用户实现：`*x`、字段、方法和隐式转换都会用到。
9. **`union`**：声明、只有一个字段的值、字段、模式；读字段要 `unsafe`。借用一个字段就借用了整个 union。
10. **`#[repr(..)]`**：`repr_of` 给出一个类型的选项。引用 packed 结构体里可能不对齐的字段报 E0793。
11. **枚举的判别值**：`enum E { A = 3, B }`，由字面量、运算和常量组成；`discriminants` 给出每个变体的值。
12. **函数指针**：`fn(A) -> B`、`unsafe fn(A) -> B`，前面可以有 `extern "C"` 等。调用约定是类型的一部分（E0308），用另一种约定的指针调用是 `ub other`；这样的函数没有实现 `Fn`（E0277）。经过 `dyn Fn` 的调用不检查约定。函数和没有捕获的闭包可以转换成它。
13. **常量参数**：只有 `const N: usize`。函数体除了用实际的数，还用另一个数检查一次类型，因为 rustc 不知道 `N` 是多少。
14. **宏**：`addr_of!`、`addr_of_mut!`、`offset_of!`，标准库的宏也可以写路径。信息里的 `{{` 和 `}}` 是花括号；除了 `panic!("{}", x)`，信息里有 `{..}` 时拒绝。
15. **函数体里的项**：结构体、枚举、`union`、实现、trait、`type`、`use`、常量、静态变量和模块。`Elab/Blocks.lean` 把一个块的项移到一个没有名字的模块里，查找名字时先看块，再看外面，和 rustc 相同。
16. **模式里的 `ref`、`ref mut`**：和默认绑定模式得到的引用走同一条路。`let` 的值是临时量时，它活到块的末尾。在隐式穿过引用的模式里写 `ref`、`mut`、`&` 是错误（edition 2024）。
17. **`Iterator`**：切片的 `Iter` 和 `IterMut`、`vec::IntoIter`、整数和 `char` 的范围，以及用户写的 `impl Iterator`（和 `impl DoubleEndedIterator`）。和 `Deref` 一样，`next` 当作类型自己的函数；`type Item` 只用来替换签名里的 `Self::Item`，没有一般的关联类型。由 trait 提供的方法写在 `Library/rust/iter.rs` 的 `Iterator` 里：`fold`、`sum`、`product`、`count`、`for_each`、`enumerate`、`rev`、`map`、`filter`、`filter_map`、`copied`、`cloned`、`collect`（只收集成 `Vec`）、`last`、`nth`、`all`、`any`、`position`、`find`、`find_map`、`by_ref`。对 `&mut I` 按值调用的（例如 `it.by_ref().map(f)`），接收者先变成 `iter::ByMut`，Rust 里没有这个类型。其他的会被拒绝，按值对 `Box<I>` 或 `&mut &mut I` 调用的，和写在程序里的 `Rev<I>`、`Map<I, F>` 等类型也会被拒绝。`v.into_iter().map(f).collect()` 总是分配新的 `Vec`，rustc 可能重用 `v` 的内存，所以 `capacity()` 和地址可以不同。
18. **数组长度**：`[u8; size_of::<S>()]`、`[u8; N * 2]`、`const N: usize = size_of::<S>();`、常量参数 `{ N + 1 }`。`Elab/Constants.lean` 在运行前算出整数和真值：运算、`if`、类型转换、简单的 `const fn`、数组常量的 `len()`、`size_of` 和 `align_of`；`Program/Lengths.lean` 提供类型的大小，大小依赖自己时报 E0391。枚举的判别值用同一段代码计算。
19. **范围**：`a..b`、`a..=b`、`a..`、`..b`、`..=b`、`..` 是 `std::ops` 里结构体的值。它们可以作切片的 `get`、`get_mut`、`get_unchecked`、`get_unchecked_mut`、`copy_within` 的参数；变量里的范围可以作下标，例如 `&s[r]`，只有 `RangeInclusive` 的变量不行。

20. **`dyn FnMut` 和 `dyn FnOnce`**：和 `dyn Fn` 一样是 `TyDynFn`，第一个参数 `TyCalls` 说明怎样调用；可以带 `+ 'a`、`+ Send`、`+ Sync`。闭包、函数和 `dyn Fn` 在 `Box`、`Rc`、引用和裸指针后面可以转换成它们。按值调用（`FnOnce`）时，捕获的变量在调用结束时析构。
21. **`?Sized`**：函数、结构体、实现、`where` 和 `impl` 类型的参数上都可以写（`Bound.BMaybeSized`）。没有它的类型参数，以及 `Vec<T>`、数组、元组等里面，不能用没有大小的类型（E0277）。
22. **`From` 和 `into`**：标准库里 `T::from(x)` 和 `x.into()` 的实现写成 `Library/rust/convert.rs` 里的函数，按两边的类型选出唯一的一个：`Rc`、`Box`、`Vec`、`String` 之间，整数、`bool` 和 `char`，`Option`、`Cell`、`RefCell`、`NonNull`、`Pin`。`convert::identity` 就是类型到它自己的那个实现。用户不能写 `impl From<A> for B`。
23. **`Pin`**：结构体，`*p` 是 `Deref::deref(&p)`。只有目标是 `Unpin` 时才能写；含有 `PhantomPinned` 的类型不是 `Unpin`，除非有 `impl Unpin`。
24. **`std::sync::Arc`**：只有一个线程，所以 `Arc` 和它的 `Weak` 就是 `Rc` 和 `rc::Weak`。
25. **`Cell<[T]>`**：指向它的指针和指向 `[Cell<T>]` 的相同，所以 `as_slice_of_cells` 不改变指针。
26. **没有语义的属性**：`#[allow(..)]`、`#[inline]`、`#[must_use]`、`#[doc = ".."]`、`#[rustfmt::skip]` 等，在 rustc 允许的位置（条目、变体、字段、参数、语句、表达式、分支）都可以写，读入时去掉；文件开头可以有 `#![feature(..)]`、`#![allow(..)]`。
27. **闭包的类型**：每个闭包表达式和每个函数有自己的类型，写成 `TyDynFn` 的第一个参数 `TyCode`：闭包是它的编号和外面函数的类型参数，函数是它的路径。两个闭包的类型不同（E0308）；放进数组或 `if`、`match` 的分支时，没有捕获的闭包和函数转换成函数指针。`Genv.codes` 记下每个闭包捕获的位置、方式和类型，所以 `size_of::<F>()`、`needs_drop::<F>()`、按字节复制闭包和约束 `F: Copy` 都和 rustc 相同；函数的大小是 0。没有 `TyCode` 的 `TyDynFn` 是 `dyn Fn`。
28. **`?`**：用于 `Option` 和 `Result`，变成 `match` 和 `return`；`Result` 的错误按第 22 项的 `From` 转换。
29. **数组的方法**：`array::from_fn`、`map`、`each_ref`、`each_mut`，中途 panic 时已经得到的元素会被 drop。
30. **比较**：`==`、`!=` 用于元组、数组、切片、`Vec`、字符串、`Option`、`Box` 等和有 `PartialEq` 的类型，两边的类型可以不同的情况和 rustc 一样（例如 `Vec<T>` 和 `[T; N]`）。`derive(PartialEq, Eq, PartialOrd, Ord, Default)` 在 `Library/Derive.lean` 里写成普通的 `impl`；标准库类型的实现在 `Library/rust/cmp.rs` 和 `Library/Prelude.lean` 里。所以比较就是函数调用，语义和借用检查都没有为它加规则。整数、`bool`、`char` 的切片整个读完才比较，和 `memcmp` 一样。
31. **关联常量**：trait 和类型的 `const N: T = e;`（trait 里可以没有值，或者给默认值）是没有参数的函数，`FnSig.is_value` 标记它；`T::N`、`Self::N`、`S::<U>::N`、`<T as Tr>::N` 是对它的调用，每次使用重新求值。求值时临时变量和 `const` 条目里的一样一直存在；`&T::N` 在 rustc 提升它的情况下是 `'static`。没有类型参数的类型的关联常量可以用在数组长度里。同时 `<T as Tr>::f` 不带调用时可以作为值（`ETraitPath`）。
32. **排序和查找**：`sort`、`sort_by`、`sort_by_key`、`sort_unstable` 等是归并排序，不超过 20 个元素时和 rustc 一样是插入排序；中途 panic 时每个元素仍然只有一份。对全序，结果和 rustc 相同，但有两点可以不同：超过 20 个元素时比较的次数和顺序；`sort_unstable` 对超过 20 个元素里相等而又可以区分的，排出的先后。`binary_search` 等和 rustc 的算法相同，所以有几个相等的元素时找到的是同一个。
33. **`try_into`、`try_from`**：整数之间、切片到数组和数组的引用、`Vec` 到数组、`Box<[T]>` 到 `Box<[T; N]>`。目标类型要由上下文给出（类型标注、参数、`unwrap()`、`ok()`、`?` 的结果），使用之后才知道的会被拒绝。
34. **`clone_from`**：`Vec`、`String`、`Box`、`Option` 等和 rustc 一样重用已有的内存，并对元素调用 `clone_from`；用户在 `impl Clone` 里写的会被调用。

### 3.3 借用检查

在 `RustLight/BorrowCheck/`，按函数实例检查，方法和 rustc 的 NLL 相同：把函数体变成控制流图，算出初始化和移动、每个引用的生命周期（区域）、每一点上有效的借用。能不能写（E0594、E0596）也在这里判断。原则是宁可漏报也不误报。用随机生成的安全程序和 rustc 比较（`random_borrow.py`，一万多个程序），接受与否和返回值都相同；第一个错误的错误码大约千分之一不同，都是一个函数里有多个错误、先后不一样。已知的漏报列在 `BorrowCheck/Check.lean` 的开头。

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
| 类型 | `f32`/`f64`、`for<'a> fn(..)`、参数以外的 `impl Trait`、用户的 `dyn Trait`、`usize` 以外的常量参数 |
| trait | 模式里的常量、泛型类型的关联常量作为数组长度、trait 里的关联类型、带类型参数的 trait（所以没有 `impl PartialEq<A> for B`）、运算符重载、枚举的 `derive(Default)` |
| 语法 | `ref x @ ..`、`(a, .., b)`、字符和字符串作模式 |
| 标准库 | `zip`、`take`、`chain` 等迭代器方法、`HashMap` 等其他集合、输入输出、格式化 |
| 其他 | 宏的展开、`#[cfg(test)]` 以外的条件编译、外部 crate、线程、`async`、FFI、内联汇编 |

还有几处 rustc 拒绝而两边都接受的：访问私有的函数和字段（B5）、没有覆盖所有值的 `match`（B6）、`static` 的类型不是 `Sync`。Lean 也不检查 `impl Deref`、`impl Iterator` 的内容是否符合 trait（E0046、E0053、E0407）；泛型函数体里的调用不满足 `T: Copy`、`T: Sized`、`T: Unpin` 这样的约束时，Lean 只看实际的类型（E0277）；`Rc` 和 `Arc` 在 Lean 里是同一个类型（E0308）；不检查 lint，所以 `#[deny(..)]` 和 `#[forbid(..)]` 不起作用。

已知有几种正确的写法在 Lean 里不能通过：

- 常量求值拒绝：长度里直接写 `if`（要先写成常量）；用来算长度的常量里有循环、可变变量、`match`、元组、带类型参数的 `const fn`。
- 类型检查拒绝：用 trait 的路径调用 `Deref::deref(&x)`、`Iterator::next(&mut x)`；约束 `T: Deref`、`T: Iterator`；`Rc<RefCell<[T; N]>>` 到 `Rc<RefCell<[T]>>` 这样的转换，最后一个字段没有大小的结构体；把 `&mut dyn FnMut(..)` 传给 `f: &mut F`（`F: ?Sized + FnMut(..)`）；`next` 的函数体里写 `Self::Item`；闭包里用了 `?`，而错误的类型要到闭包外面才知道；数组或 `vec!` 的第一个元素是 `&&mut T`，后面的是 `&T`（rustc 会把第一个也转换成 `&T`）。
- 运行时误报 `ub uninit`：闭包里的 `match` 按值取走元组的两个以上部分，又漏掉至少一个，漏掉的部分之后在闭包外面使用。这时 Lean 捕获整个元组。`let (x, _) = p` 和只取一个部分的 `match` 没有这个问题。
