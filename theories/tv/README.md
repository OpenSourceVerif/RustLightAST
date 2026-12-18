# RustLight 函数精化与验证

这里验证给定的 RustLight 函数对原 Isabelle/HOL 函数的实现。先固定调用范围和规格，再检查具体代码。单态入口、指定实例的验证以及泛型接口的完整验证有不同的证据要求。

## 设计与实现逐项对照

2026-12-15 在 ZJULab 运行 Isabelle2025。**完整**表示本行写明的命题已有定义和机器检查，或本行规定的项目约束已经落实。**部分**表示已有可以单独使用的结果，最后一列说明余下依赖。**当前无法实现**表示在明确保留的前端或语义边界下尚无相应的执行对象。范围外的研究目标另列。

| 编号 | 已确定的要求 | 状态 | 实现和验收证据 | 适用范围、未完成的原因 |
|---|---|---|---|---|
| 1.1 | 源端采用原 HOL 函数，code equations 只用于改写 | 完整 | [TV_Fn_Spec](TV_Fn_Spec.thy) 的 `fn_refinement` 直接使用 `f x` | 每个验证任务需指定真实的 HOL 常量。样例的数学函数不能自动替代其他翻译任务的源函数。 |
| 1.2 | 正常域内完全正确，域外可另证部分正确 | 完整 | [TV_Refine](TV_Refine.thy) 的 `runs`、`safe_outcome`，[TV_Fn_Spec](TV_Fn_Spec.thy) 的 `fn_refinement_fuel`、`fn_refinement_partial`、`partial_refinement_observation` | 域内必须正常返回，部分正确性允许 panic 和超时，排除 stuck 与泄漏的 return。扩大域需另证，见 [add_one_safe](TV_F1_Test.thy)。 |
| 1.3 | 带 fuel 的确定性大步语义，可按输入证明终止 | 完整 | [TV_Mem_Props](TV_Mem_Props.thy) 的 `eval_call_mono`，[TV_Recursive_Test](TV_Recursive_Test.thy) 的 `countdown_correct` | 归纳覆盖全部 u32。单次超时不能判发散，无物理栈空间或运行时长保证。 |
| 1.4 | 保留单层 AST 与现有 parser/printer 工作 | 完整 | [TV_Entry_Test](TV_Entry_Test.thy) 经 parse、resolve、elaborate 接入。会话见 [ROOT](../ROOT) | 栈槽失效只涉及存储、求值和相应证明。保留单层 AST、elaboration 和往返证明。 |
| 1.5 | 明确安全信任边界 | 完整 | rustc 负责借用和生命周期检查。TV 仍需证明数学表示、观察结果、资源变化、实例公理 | 以前提方式信任同一份代码通过 rustc。没有形式化 rustc，也未增加对 rustc 方法选择的默认信任。 |
| 2.1 | 数学域、输入表示、输出表示、资源效果四项独立 | 完整 | [TV_Fn_Spec](TV_Fn_Spec.thy) 的 `fn_spec`、`fn_pre`、`fn_post`、`fn_refinement_iff` | `Post xs s v t` 同时看到实参、初态、返回值和终态。 |
| 2.2 | 从目标侧固定合法调用，所有输入解释都必须正确 | 完整 | [TV_Fn_Spec](TV_Fn_Spec.thy) 的 `target_covered`、`validated_all_interpretations`、`uncovered_call` | 在给定范围内先有解释，再由同一次正常执行满足每个合法解释。范围是否完整属于 2.4。 |
| 2.3 | 单独检查承诺支持的源输入能否构造调用 | 完整 | `source_covered`，以及 [按值与栈槽](TV_Spec_Test.thy)、[任意位置](TV_Write_Test.thy)、[Box](TV_F1_Test.thy) 的覆盖定理 | 它是独立义务，不会改变目标到源的精化方向。 |
| 2.4 | 封闭世界中的全部 Rust 合法实例，不能先用 HOL 类约束过滤 | 部分 | [TV_Operations](TV_Operations.thy) 的 `validates_instances`、`validated_dispatch`，以及 [TV_Marker_Test](TV_Marker_Test.thy) 对两份生成物的实际检查 | 一般的实例集合还需要类型参数绑定、替换、约束求解和方法选择依据。当前单态前端无法给出完整集合。 |
| 2.5 | LLM 提供的辅助规格必须推出独立固定的目标 | 完整 | [TV_Fn_Spec](TV_Fn_Spec.thy) 的 `implements_spec`、`validate_by_spec`，[TV_Contract_Test](TV_Contract_Test.thy) 的两个 `reject_*_certificate` | 前提覆盖正确方向，输出和效果都必须蕴含原要求。不能防止任务作者一开始就选错公开规格。 |
| 3.1 | 数学值以关系表示，位置读取通过 `rel_at` | 完整 | [TV_Place_Rel](TV_Place_Rel.thy) 的 `value_rel`、`place_rel`、`rel_at`、`ref_iff` | 整数的标记与数值由 `rel_int` 联系，合法数值范围由函数域或调用范围另行约束。 |
| 3.2 | 统一用 `place set`，区分依赖与独占、可变借用、共享 | 完整 | [TV_Resources](TV_Resources.thy) 的 `represented`、`compatible`、`resource_join`、`sibling_loans`；[TV_Contract_Test](TV_Contract_Test.thy) 的 `shared_resource_pair` | 依赖集允许冗余和共享。显式请求独占时检查前缀重叠。集合表达一次规格中的资源要求，生命周期和释放见 3.9。 |
| 3.3 | 完整、有限、可读、局部保持；唯一性按需 | 完整 | [TV_Place_Rel](TV_Place_Rel.thy) 的 `wf_rel`、`wf_frame`、`unique_rel`，列表和树均有实例证明 | 内存扩展只约束长度，局部保持还要求依赖位置的观察相同。 |
| 3.4 | 标量、二元组、任意元组、命名字段、枚举、Box、Rc、两类引用 | 完整 | [TV_Place_Rel](TV_Place_Rel.thy) 的 `rel_pointer`、`rel_pair`，[TV_Data](TV_Data.thy) 的 `fields_of`、`tuple_shape`、`struct_shape`、`ctor_shape` 及良构性引理 | 对应当前 rval。结构体要求字段名互异并按给定顺序排列。缺少独立运行时表示的类型不在此范围。 |
| 3.5a | 沿 HOL 值结构递归，值与资源分别定义 | 完整 | [TV_List_Rep](TV_List_Rep.thy)、[TV_Resources](TV_Resources.thy) 的 `list_resources`、[TV_Tree_Test](TV_Tree_Test.thy) 的 `owned_tree_frame`、`owned_siblings` | 区分数学值相同与重复占用地址。数据表示递归的终止性与 Rust 执行终止性分别证明。 |
| 3.5b | 自动构造常规 ADT 的关系及基础性质证明 | 部分 | [TV_Data](TV_Data.thy) 的 `tv_shape` 组合证明方法，已用于 [树](TV_Tree_Test.thy) | 已知字段映射后可组合证明良构性。任意 datatype 的自动提取和关系生成还需确定 HOL 构造器到 Rust 声明、装箱位置和优化后布局的映射格式。 |
| 3.6a | 元素表示和资源参数化，证明只依赖实际所需操作 | 完整 | [TV_Generic_Test](TV_Generic_Test.thy) 的 `is_empty_tv`、`bool_tv`、`box_bool_tv`，另有两个非空输入见证 | 对给定构造器、函数查找和类型前提证明判空正常返回。两个单态环境手工实例化，不宣称验证任意泛型源码。 |
| 3.6b | Clone、Copy、相等与顺序分开陈述 | 完整 | [TV_Refine](TV_Refine.thy) 的 `clone_rel`、`copy_at`，[TV_Operations](TV_Operations.thy) 的 `partial_clone`、`clone_box_rc`、`copy_spec_iff`、`primitive_comparisons` | 对当前内建操作成立。Copy 依据 `copy_ty`，比较覆盖 bool 与整数。自定义方法需要单独的调用定理。 |
| 3.7a | 实例公理独立于方法，验证已选方法及 panic 占位 | 完整 | [TV_Trait_Test](TV_Trait_Test.thy) 的 `nat_implements`、`of_bool_total`、`swapped_rejected`、`panic_rejected` | 对显式方法表和已解析的分支证明。方法表与泛型 Rust 原文的对应仍属 3.7c。 |
| 3.7b | 真实 ZeroNeqOne 两版生成物的实例约束回归 | 完整 | [TV_Marker_Test](TV_Marker_Test.thy) 的 `parsed_candidates`、`original_violates_marker`、`fixed_passes_marker` | 只检查两个固定类型、特定 impl 头和 Collapsed 的两个 Only 方法体。Nat 用 0、1 解释。修复版通过这个必要条件，无完整函数精化结论。 |
| 3.7c | 从泛型原文执行并证明 `no_collision` 全部合法实例 | 当前无法实现 | [当前环境登记](../elab/RL_Env.thy)、[名称解析](../elab/RL_Resolve.thy) 与 [单态子集](../syntax/RL_Syntax_Util.thy) | 缺少多态 elaboration、trait 实例选择、方法体实例化和对应证明。已决定该阶段后置，不能把人工选定的调用当成原文执行。 |
| 3.8a | 函数值表示及重复调用 | 部分 | [TV_Call_Rules](TV_Call_Rules.thy) 的 `tv_direct_spec` 复用普通函数规格。工作区独立原型 `tv-hof-RzHty2/HOF_Probe.thy` 已证明 `item_iff`、`invoke` 和 `twice` | 已确定用代码与捕获环境表示闭包。调用须保持同一数学函数的解释。原型以应用语义为参数，尚未纳入正式会话。 |
| 3.8b | 执行捕获闭包、`dyn Fn` 和 `Rc<dyn Fn>` | 当前无法实现 | [RL_Values](../semantics/RL_Values.thy) 的 `VFunction` 仅携带路径 | 需要接入捕获环境的构造与访问、共享句柄和动态调用。原型与原生测试均不能替代对生成代码的 RustLight 执行证明。 |
| 3.9a | 读写、投影、局部保持、移动、分配与克隆 | 完整 | [TV_Write](TV_Write.thy) 的 `project_other`、`write_effect`、`frame_disjoint_write`，以及 [TV_Refine](TV_Refine.thy) 的 `moved_box_contents`、`box_new_footprint` | `writes_only` 保持所有原先可读且不重叠的位置。移动内容须证明它不依赖失效的外层根及其子位置。 |
| 3.9b | 统一资源转移与生命周期效果 | 部分 | [TV_F1_Test](TV_F1_Test.thy) 的 `make_pair_box_validated` 保证第二个 Box 来自原实参、第一个是新分配且分离的 Box | 已覆盖指定的转移、共享和写回。一般的重借用、释放与析构顺序需先确定资源效果协议。 |
| 4.1–4.2 | 正常调用返回时的栈槽失效 | 完整 | [RL_Stack_Props](../semantics/RL_Stack_Props.thy) 的 `new_slots_dead`、[TV_Mem_Props](TV_Mem_Props.thy) 的 `eval_call_keeps_dead`、[TV_Place_Rel](TV_Place_Rel.thy) 的 `represented_after_call` 和 `no_local_reference` | 调用者的旧栈槽保留执行后的内容。新栈槽标为 `StackDead`。块和临时量的更早失效时机见下一行。 |
| 4.3–5 | 作用域、资源与执行语义 | 部分 | 正式会话沿用 [RL_Store](../semantics/RL_Store.thy) 与 [RL_Semantics](../semantics/RL_Semantics.thy) | 已覆盖块作用域、临时量、Rc 强引用和普通清理。尚未覆盖异常展开、用户自定义析构和分配失败。 |
| 6 | 组合式规则及正反验收 | 部分 | [直接结论](TV_Contract_Test.thy)、[错误程序](TV_Mutant_Test.thy)、[递归与溢出](TV_Recursive_Test.thy) | 已覆盖本文使用的语句和调用。规则集对完整 Rust 或未来的新构造没有完备性证明。 |
| 7 | LLM 与 Isabelle 分工 | 部分 | [TV_Audit](TV_Audit.thy) 检查证明依赖，`tv_shape`、`action_structure` 与 `validate_by_spec` 承担确定性检查 | 已经能接收人工或模型提出的辅助引理。自动确定公共边界、批量产生任务和调用模型的协议尚待设计。 |

完整 Rust 安全证明、外部用户自定义实例、用验证反馈改进代码生成均在本阶段范围之外。翻译器仍以 `948e329` 为基线，`21a2d14` 仅作为对照。

## 存储的访问条件

[RL_Store](../semantics/RL_Store.thy) 区分地址层的 `allocated`、`live` 与位置层的 `readable`、`writable`。可写性只规定底层存储能否更新，不代替 rustc 的借用检查。无效根更新返回 `None`，无效位置写入产生 `ResStuck` 并保留原内存。

[RL_Stack_Props](../semantics/RL_Stack_Props.thy) 中的 `readable_iff`、`writable_iff` 分别刻画读写动作何时成功。[TV_Write](TV_Write.thy) 中的 `write_effect` 要求位置可写、新值完整，允许重新初始化已移出的字段。读改写还要读到旧值。[TV_Write_Test](TV_Write_Test.thy) 用 `read_write_iff` 和 `place_calls_iff` 刻画可变参数的调用范围。`rc_not_mutable` 排除对 Rc 内容的普通写入。

`memory` 只包含 `stack_slots` 与 `heap_cells`。`StackValue v`、`BoxValue v` 分别保存栈值和独占堆值。`RcValue n v` 将强引用数与共享值保存在同一单元。`clone_frame` 允许追加分配和增加正的强引用数，保持已有单元的种类与内容。`heap_agrees_on` 要求指定单元完全相同，包括计数。`agrees_on` 要求指定位置的读结果与共享属性相同。

## 正常返回时的存储与证明

[RL_Store](../semantics/RL_Store.thy) 中，`StackMoved` 和 `BoxMoved` 允许重新初始化。`StackDead` 和 `HeapDead` 的根及任意字段都不能读取、写入或移出。分配只在表尾追加，失效的编号永不复用。`mem_extends` 和 `valid_stack` 只描述长度和下标范围，可读性由 `observes` 和 `valid_footprint` 描述。

[RL_Basic](../semantics/RL_Basic.thy) 的 `finish_call` 在每层调用前记下栈长 `n`。正常返回时，`cleanup_from n` 逆序清理新槽中仍由本次调用持有的资源，再将新槽标记为 `StackDead`。前 `n` 个槽保留调用中的写回。移入返回值的所有者继续持有堆对象。panic、超时和卡住的终态原样传递。

[TV_Refine](TV_Refine.thy) 的 `tv_fn_one` 在处理后的内存上检查调用后置条件。`runs_call_stack` 给出新增栈槽失效及旧失效槽保持的保证。`runs_represented_after_call` 对满足 `wf_rel R` 且已证明 `R t F w x` 的终态表示，推出 `F` 中所有栈位置在调用前已分配。允许依赖新堆单元。引用值本身不能证明其目标有效。

[TV_Lifetime_Test](TV_Lifetime_Test.thy) 覆盖可变引用写回、返回调用者引用、嵌套调用和返回局部引用。最后一个反例绕过 rustc，检查失效目标及其读写结果。rustc 对同一源码报 E0515。

## 对旧 TV_Refine 的取舍

| 原设计 | 核查后采取的措施 | 可观察的区别 |
|---|---|---|
| `runs`、`reaches`、fuel 单调性与顺序组合 | 保留。它们只谈执行与终态，未绑定特定表示。 | `validated_all_interpretations` 用同一执行结果满足全部合法输入解释。 |
| `value_rel` 使用堆编号 | 移除并统一到 `TV_Place_Rel`。原始存储保持引理仍可谈堆下标。 | `heap_unchanged_is_insufficient` 给出堆不变、栈引用却改变含义的反例。 |
| 二元组强制两份依赖互斥 | 并集合并依赖，独占另用 `compatible` 或 `separated`。 | 同一位置可共享读，独占父子路径会被拒绝。 |
| 克隆的所有依赖必须是新堆单元 | 由 `clone_rel R E` 显式指定效果，支持组合。 | Rc 可沿用原位置，Box 可分配新根且内部仍共享。 |
| 旧 Box 关系用集合差排除外层根 | 将移动所需的分离性移入移动规则。 | 现在同时证明原根不可再读和内部表示保持。 |
| 函数后置条件缺少初态 | 总正确性、部分正确性和调用规则统一改为 `Post xs s v t`。 | 在原来的 Box 测试中可以直接比较初态堆长，证明克隆位置新鲜。 |

## 最终命题与阅读顺序

令 S 为外部固定的规格，C 为约定的 Rust 正常调用范围。证明 `validates_entry ge p C f S` 需要两个命题。

```text
∀vs s. C vs s ⟶ (∃x. fn_domain S x ∧ input_rel S x vs s)

∀x vs s. fn_domain S x ∧ input_rel S x vs s ⟶
  (∃v t. runs (λk. eval_call k ge p vs) s v t ∧
         output_rel S (f x) vs s v t ∧ effects S x vs s v t)
```

1. 先看 [TV_Contract_Test](TV_Contract_Test.thy) 的 `inc_concrete`、`field_call` 和 `count_concrete`。加一限定在 `0 ≤ x < u32::MAX`，递归判例覆盖全部 u32。按值返回、引用写回和已有内存保持都可直接检查。
2. 再看 [TV_Fn_Spec](TV_Fn_Spec.thy) 的 `validated_all_interpretations`。同一调用可以有多个输入解释。执行结果必须同时满足每一种解释。
3. 最后看 `validate_by_spec`。辅助规格可使用不同的数学类型，但它的输入见证必须在看到执行结果之前确定，且其整个后置条件要推出原规格。若让模型同时改写最终的 C、f、S，空范围或恒真输出仍然会造成空真。

## 构建与信任

在 ZJULab 工作区根目录运行以下命令。

```bash
source ./env.sh
export no_proxy=localhost,127.0.0.1,::1
"$ISABELLE" build -b -d Isabelle2Rust -d RustLightAST/theories \
  -o quick_and_dirty=false -o threads=4 RustLight_TV
```

2026-12-17 在 ZJULab 复核， [TV_Audit](TV_Audit.thy) 检查了 149 条符号事实和 28 条具体输入事实。前者要求无 oracle，后者只允许 `Code_Generator.holds_by_evaluation`。源码解析、具体方法查找和错误程序的具体执行部分使用代码求值。测试数据类型关闭了未使用的 Quickcheck 全枚举和 narrowing 生成器，避免它们自动引入带 `skip_proof` 的辅助等式。

这些结论相对于当前 RustLight 解释器、给定的对应关系和域。本轮没有证明整个解释器与 rustc 等价，也没有验证整个翻译器对所有源程序都正确。
