# 第三层的表示推导、有限归纳和固定分解实验

## 阅读入口

**自动化会话建立在[直接证明](../direct/)之上。** 执行精化从 [TV_Unified](methods/TV_Unified.thy) 读起，覆盖义务从 [TV_Task](methods/TV_Task.thy) 读起。

| 目录 | 主要内容 |
|---|---|
| [representation](representation/) | 推导数据表示和输入形状 |
| [methods](methods/) | 选择证明方法、分类讨论、复用已有事实 |
| [calls](calls/) | 函数入口、方法解析、借用与回调 |
| [expressions](expressions/) | 构造子、积、绑定、模式与守卫的求值 |
| [resources](resources/) | 复制、分配、返回与清理 |
| [recursion](recursion/) | 递归调用、覆盖与多次调用的效果 |
| [tests](../../../tests/isabelle/automation/) | [回归理论](../../../tests/isabelle/automation/TV_Automation_Test.thy)与[Rust 输入](../../../tests/fixtures/automation/) |

按[环境要求](../../../docs/EXPORT.md)准备相邻仓库，在 RustLightAST 根目录构建自动化与关系型 WP 的回归会话。

~~~bash
isabelle build -b -d ../Isabelle2Rust -d theories -o threads=4 RustLight_TV_Automation_Tests RustLight_TV_RWP_Tests
~~~

[TV_Automation_Test](../../../tests/isabelle/automation/TV_Automation_Test.thy) 使用独立 Rust 样例，覆盖泛型递归枚举、缺失分支报告和同目标的两种证明方向。方法都生成 Isabelle 证明。

## 从数据类型到资源定理

[TV_Derive_Link](representation/TV_Derive_Link.thy) 的 setup 接收环境、模块名和按字段依赖排序的表示名与 HOL 类型。它由 HOL 数据类型名生成 Rust 类型名候选，保留构造器名，在符号表中查路径，核对 check_definitions、构造器顺序、实参化后的字段和结果类型。enum_layout 只接受无字段或元组变体，直接递归字段要求唯一 Box。类型实参必须具体，非递归字段需有已登记的表示，当前初始库只有 bool。每份理论调用一次，保存 verified_layout 作为独立的前端求值边界。名字或类型不匹配时保留失败。

[TV_Derive](representation/TV_Derive.thy) 用 Isabelle datatype 提供的递归器构造表示，调用结构归纳，用递归方程、各字段的 exclusive_shape、ctor_exclusive 与 box_exclusive 求解。每个类型得到表示定义与后缀为 _exclusive 的引理，推导禁用额外 oracle。布局检查和资源定理分开记录。资源定理只保证该表示下的良构性、保持、克隆和释放。合法调用的覆盖、公开出口和执行结果还须另证。

## 有限归纳和缺口

[TV_Cases](methods/TV_Cases.thy) 用已提供的归纳规则、已证明的局部推导和化简等式。tv_induct 依次检查候选的参数数量、类型和不变量末尾的不同自由变量。每个分支只允许从假设或登记的等式关闭局部前提。限时 120 秒，目标须全部解决。tv_induct_gaps 保留第一次适用分解中的所有未解目标，并输出类型、假设、构造器和候选规则。tv_cases 与 tv_residuals 适用于已完成归纳拆分的目标。

若提供了逐题不变量、归纳规则或分支推导，实验须记录辅助来源。方法不认证检索库的来源，最终入口仍应独立运行 TV_Certificate.check。

## 固定分解对照

[TV_Fixed](methods/TV_Fixed.thy) 在布尔子语言中先建立同一前序分解，再用 fixed_fwd 或 fixed_wp 消费。两条路径应逐项比较 PLAN、目标与规则数量。BODY 以微秒记分解后的证明时间，TV_COST 以秒记方法用时，NODE 报告该步开始时的子目标大小。两种路径都要求两个分支的证明。执行时仍依照短路语义。

[TV_Fixed_WP](methods/TV_Fixed_WP.thy) 用后续条件表达固定内存下的布尔求值，由同一组已证明的语义规则导出。该实验与旧 rvcg 独立。

## 递归调用之间的保持断言

[TV_Preserve](methods/TV_Preserve.thy) 从显式供应的局部事实出发，按登记顺序应用已证的 Horn 规则。推导至多三轮，最多保存 96 条不同的事实，单次方法限时 120 秒。作为种子的事实必须是没有未实例化项变量的 HOL 命题。带前提或仍含项变元的候选不会进入事实表。方法可以化简和空集求交的条件，其他分离前提需要已有证据。它检查输入规则与事实的 oracle，并保留 Isabelle 的推导。调用方仍需审计完整入口。

- `tv_carry rules : facts` 用原有或新推导的事实关闭当前目标。
- `tv_follow call that : rules : facts` 按顺序实例化带有 obtains 结论的调用规则，回溯选择与当前目标相符的实参，再用当前的 that 处理返回事实。带全称 fuel 参数的返回前提可作为规则使用。参见 [两次堆扩展后的调用](../../../tests/isabelle/automation/TV_Automation_Test.thy)。
- `FRAME` 记录候选断言和轮次，`FRAME_USED` 记录最终选用的调用前提，`FRAME_RESULT` 记录完成状态、用时和规则名。组合出的匿名规则名可能显示为 unknown。失败时 `FRAME_OPEN` 保留原始义务。将配置 `tv_preserve_enabled` 设为 false 后，方法只使用直接给出的事实，可用于同目标对照。

调用契约、归纳分支、前序执行效果与可用规则仍需调用方提供。推导不会生成新递归不变量。

## 递归调用返回新分配的独占盒

[TV_Box_Result](resources/TV_Box_Result.thy) 将返回表示和旧堆效果分开。fresh_result P s t v 要求返回值在终态满足 P，整个足迹相对于初态新鲜。box_effect s F t 允许堆增长，要求原栈后只追加失效槽、F 中的旧单元被释放，其他旧单元不变。两者均未限制新分配单元的总数。

- box_effect_keep 用足迹不相交证明旧表示在调用后仍可使用。
- box_result_clone 把消耗副本的调用接到克隆之前的状态。副本必须位于新鲜区。
- box_result_alloc 将结果装箱，保留原有的释放义务。
- box_result_exit 允许进入子调用前移动原输入中的单元。退出需要另证清理范围、栈前缀恢复和堆长度，再得到调用者视角的返回表示和效果。

这些规则使用 exclusive_shape 的保持性质。独占盒的释放规则不能直接套用到允许共享的 Rc。调用者还须证明具体执行、足迹条件及入口契约与上述关系的衔接。TV_Automation_Test 检查了克隆后装箱的正向推导，并检查缺少分离证据时保持推理不能关闭目标。

fixed_fwd、fixed_wp 先匹配 scalar_entry，再按顺序匹配 scalar_call 和传入的准备式。若接口或准备式不适用，方法保留原目标并分别记录 TV_BLOCK 的 scalar_entry 或 scalar_call，允许后续策略继续。未产生 PLAN 时不计为函数体搜索。

## 资源型入口与局部证明复用

[TV_Resource_Entry](calls/TV_Resource_Entry.thy) 用同一组方法打开两个不同的目标。`resource_refinement_iff` 从 `fn_refinement g p f (interface C I Out E)` 和调用准备式得到等价的关系型 Hoare 判断，保留初态和原始输出、效果。它只要求处理满足 `C` 和 `I` 的输入对。源覆盖和目标覆盖都要另外证明，才能验收完整 TV。`resource_entry_iff` 仍支持 `validates_entry`，此时需要额外提供目标覆盖。两条规则均保留形参绑定、返回捕获和退出清理。

* 对 `fn_refinement` 使用 `apply (resource_entry prep)`。对 `validates_entry` 使用 `apply (resource_entry prep cover)`。两者都只做入口等价变换，随后可直接使用已有执行引理。
* `apply (resource_bind input_def intact_facts)` 继续走正常结束的充分规则。输入定义须能展开出实参列表和表示证据。方法逐个检查变量形参对应值的完整性，并按原顺序更新内存和局部变量表。提前返回仍需在上一层处理。
* 按接口注册 `[tv_entry_input]` 和 `[tv_entry_intact]`。只有旧目标 `validates_entry` 还需要 `[tv_entry_cover]`。`apply (resource_start prep)` 组合这两步并对块内第一条语句或尾表达式应用规则。首项为 `ECall` 时另传静态事实 `item_callee ge f` 或其否定。构造器路径也可能出现在调用位置。保留所有后继目标，不能把该方法成功等同于完成翻译验证。[装箱测试](../../../tests/isabelle/automation/TV_Resource_Entry_Test.thy) 给出含栈清理和堆效果的完整例子。

[TV_Reuse](methods/TV_Reuse.thy) 为结构化证明提供三个局部方法。用 `[tv_keep_rules]` 注册表示保持或副条件引理，用 `[tv_call_rules]` 注册调用规则。已有的局部假设也可进入候选集。`by tv_rec` 先匹配 obtain 的结果，再回溯求出调用前提。`by tv_invoke` 处理有前提的直接调用，`by tv_keep` 关闭局部资源目标。默认限制为三层、2048 次候选尝试和 10 秒。设 `tv_reuse_enabled = false` 可单独停用保持规则和空交集规则，局部事实和调用选择仍然可用。见[正负测试](../../../tests/isabelle/automation/TV_Reuse_Test.thy)。

两组方法均不依赖 WP。具体程序的链接事实、接口和归纳证明仍须另行建立。

## 模式选择与共享借用调用

* [TV_Match_Dispatch](expressions/TV_Match_Dispatch.thy) 的 `apply (tv_dispatch links)` 接在 `resource_start` 的匹配目标后。按输入表示注册构造器消去引理 `[tv_match_cases]`，给出构造器查找和复制属性等静态事实。方法确定外层构造器或字面量测试涉及的位置数，按消去规则和局部前提的匹配顺序分解输入，支持本层变量组成的元组。每个分支都须证明前面的模式未命中、当前模式命中以及绑定成功。模式测试用三个 Suc 的展开界，适合浅层模式。表示消去顺序不合适或嵌套太深可能停下。结果保留分支主体、退出清理和原后置条件。后续可单独用源方程改写。
* [TV_Borrow_Call](calls/TV_Borrow_Call.thy) 的 `apply (tv_borrow_call item)` 使用已证明的路径事实，按实参顺序处理一个或多个变量的共享借用，留下内层 `eval_call` 及调用后的义务。这里只推进外层调用。
* [TV_Borrow_Wrapper](calls/TV_Borrow_Wrapper.thy) 的 `tv_wrapper` 从辅助函数的执行契约证明单参包装器的执行和退出效果。输入按值移动，在尾调用中被共享借用。用 `[bw_rules]` 注册 `bw_fixed`、`bw_fresh` 或适配后的引理，分别处理固定值且旧堆不变的辅助结果和新分配的独占结果。前者对辅助调用的栈只允许追加失效槽。方法可以从局部环境选取准备式、函数查找和非 Copy 事实。辅助定理、表示和必要的数据法则由调用者给出，如 `by (tv_wrapper law r borrowed[OF law])`。设 `tv_wrapper_context = false` 可改为手工传入静态事实。方法只接受能闭合的目标。

三种方法可以分开使用。两种调用方法分别用于留下内层义务和消费已有的内层契约。函数级输入覆盖和对公开接口的核对仍需独立证明。
