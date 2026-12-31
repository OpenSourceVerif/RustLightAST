# 原始接口的公共定理库

[TV_Library](TV_Library.thy) 为两种原始接口提供可复用的 Isabelle 定理。调用者导入 `RustLight_TV_Library.TV_Library`，按判断或结构从下表的 `named_theorems` 集合取规则。库不读取具体函数的清单、调用者答案或测试文件。

## 按目标选规则

**R、T、S 分别保留执行、目标覆盖和源覆盖的证明义务。** [TV_Entries](TV_Entries.thy) 对一阶接口 `p4_spec` 与扩展接口 `p4_extended` 各有三条入口规则。应用后都要证明剩余前提。类型族还须履行准入、准备、分派、类型类与双向量词义务。同一组表示必须同时满足模型、R、T 和 S。

**两个入口都使用同一条[执行精化定义](../specification/TV_Interface.thy)。** `fn_return_iff` 和 `p4_return_iff` 分别连接普通函数与带类型实参或方法的调用。`tv_groundI` 与 `tv_extendedI` 经等价定理恢复原始入口命题。$O(f(x),r)$ 只看返回值和终态，$E(q,r)$ 只看 Rust 调用与执行结果。`return_property_preservation` 在可达结果的解释唯一时迁移源性质。

| 集合 | 适用条件与保留的义务 |
|---|---|
| `tv_refinement_rules` | 任意合法状态与相关输入。须证明正常返回、结果表示和原接口的资源效果 |
| `tv_target_rules` | 对每个合法目标调用构造源输入，保留同一组实参、内存和借用 |
| `tv_source_rules` | 对每个源值构造目标实参和内存，扩展接口还须证明所有权计数和分离 |
| `tv_representation_rules` | [解码](TV_Codecs.thy)保留足迹与资源。多参数通过剩余参数递推，允许共享借用 |
| `tv_datatype_rules` | 元组、构造器和盒子的字段必须满足布局与分离条件。不同标签判别需要互异性 |
| `tv_memory_rules` | [保持](TV_Storage.thy)要求可达位置的观测、存储扩张及存活计数。框架规则要求明确的所有权范围 |
| `tv_ownership_rules` | 移动、释放、恢复借用和分配受所有权闭包与引用计数限制。新堆单元若游离于结果必须已释放 |
| `tv_arithmetic_rules` | [数值适配](TV_Arithmetic.thy)区分非负 BigInt、带符号封装和机器范围。Checked 运算保留 panic 分支 |
| `tv_induction_rules` | [递归](TV_Induction.thy)要求良基下降，互递归可带标签。最小与最大不动点的展开需单调性 |
| `tv_call_rules` | [调用](TV_Families.thy)需匹配实例、前置条件和清理。重复调用回调需保持接收者和资源。超时不能推出结果 |
| `tv_family_rules` | 类型准入、实例准备、分派和表示模型分别检查。`p4_rep` 要求非空、类型正确、唯一且对保持的环境稳定 |
| `tv_coverage_rules` | [输入构造](TV_Placement.thy)可组合无堆所有者的值和共享参数。[Peano](TV_Structural.thy) 使用有足迹的装箱表示，源方向对按值输入构造见证，目标方向也允许共享借用 |

**覆盖规则也可揭示原接口无法满足的条件。** 例如 `tv_unbounded_input` 需要一个属于原源域、编码大于目标上界的值，还要证明两边的实参关系确实要求同一个机器整数。[回归用例](../../../tests/isabelle/library/TV_Library_Test.thy)同时证明一类 U128 接口的目标覆盖和源覆盖的否定。这一结论不能直接推广到任意函数或适配。

## 审计和回放

[独立会话](../../../tests/isabelle/library/)从已构建的父会话读取全部规则。它检查未解除假设、额外类型类前提、未决合一、跳过证明、oracle 和测试依赖。导出的每条记录包含命题、前提数、命题摘要及第一层具名证明依赖。另存完整证明图涉及的理论名。

[回放工具](../../../tools/tv/library/)按原始类型、声明约束与原始包重验各个项。Pure 的 `prop` 不满足 `HOL.type`，可读回的原始项仍可能无法实例化库定理。遇到这种情况保留原项与缺失条件，禁止替换类型、补设实例或缩小源域。
