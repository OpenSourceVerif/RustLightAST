# 覆盖与实例资格

按[环境要求](../../../docs/EXPORT.md)准备相邻仓库，在 RustLightAST 根目录运行以下命令。覆盖测试与直接证明、自动化示例共用一组回归会话。

```sh
isabelle build -b -d ../Isabelle2Rust -d theories -o threads=4 RustLight_TV_Automation_Tests RustLight_TV_RWP_Tests
```

[TV_Populate](TV_Populate.thy) 用 realizable P 表达对每个初始内存都能在原堆后追加有限个单元得到一个符合 P 的值。新值的全部资源位于追加部分，原栈不变。constructible 还要求该表示满足 exclusive_shape。realize_pair 顺次构造两个值，用 appended_frame 保持第一个值的表示，再用 roots_apart 证明足迹分离。可对相同的数学值调用两次。

先按 [TV_Derive_Link](../automation/representation/TV_Derive_Link.thy) 建立表示，再用 `local_setup \<open>TV_Populate.derive ["flag_rep", "trail_rep"]\<close>`。名称按字段依赖排序。方法从表示定义取得类型，对每个 HOL 值做归纳，使用布尔、独占 Box 和构造器规则，产出以 _constructible 结尾的符号定理。要证明具体调用的源端覆盖，还需把该表示接到公开输入关系并满足调用范围的其他限制。

[TV_Closed_Trait](TV_Closed_Trait.thy) 证明封闭环境下的一条充分条件。对走 prepare_instance 的顶层函数，若解析后的 where 包含能唯一消解到用户 trait 的约束，且实现表和已知约束均为空，则 blocked_path 可推出任意类型实参的 prepare_call 都为 None。此结论不涉及外部补入实现后的环境，也不涉及函数执行结果。应用先检查原包、路径、定义和 blocked_path，再用 no_call。证明不更改实例检查语义。

[TV_Coverage_Test](../../../tests/isabelle/automation/TV_Coverage_Test.thy) 检查递归类型的两个独立实例、空表示、给定约束与空 where 三个边界条件。
