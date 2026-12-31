# 第三层直接组合

按[环境要求](../../../docs/EXPORT.md)准备相邻仓库，在 RustLightAST 根目录构建直接证明、自动化与关系型 WP 的回归会话。

```bash
isabelle build -b -d ../Isabelle2Rust -d theories -o threads=4 RustLight_TV_Automation_Tests RustLight_TV_RWP_Tests
```

[TV_Relational](../rel/TV_Relational.thy) 给出共同的 `rel_hoare`、`forward_bind`、后置调整、源等式、调用规则和入口桥接。中间断言同时引用起点、HOL 值、运行值和终态。正常执行采用 `exec`，所有足够大的 fuel 均返回同一个结果。历史 WP 的规则仍在 [rwp](../rwp/)。

## 输入和方法

[TV_Resolve](TV_Resolve.thy) 按模块和名称查候选，重建实际的 `prepare_call` 方程。它检查 `check_definitions`、完整路径各符号、函数体、参数和所在环境，入口限于顶层模块。无类型实参时使用 `TV_Resolve.certify`，显式实例使用 `TV_Resolve.certify_instances "ge" "M" [("f", [@{term TyBool}])]`。类型实参和完整函数体一起出现在经检查的等式中。单个实例的函数体不能推出其他实例或全输入调用的保证。对应 HOL 常量、导出清单、包摘要和公开契约由调用方固定。名字匹配本身没有给出精化证明。前端检查使用代码求值。

[布尔样例](../../../tests/isabelle/automation/TV_Forward_Test.thy) 展示两个方法。调用形如 `by (tv_pair prepared source_def)`。Target 先用待定数学值匹配目标 AST，再证明它等于指定结果。Pair 用已证源方程分解守卫、短路运算和分支，读值、克隆和块可保持当前源子项。两者均使用 [bval](TV_Forward_Bool.thy) 断言返回值和未变内存。当前规则要求两边分支都能单独证明，适合无副作用的表达式。求解失败不证明译文有误。

对已解释为 D 的 Peano 布局，调用形如 `by (tv_owned_pair D prepared layout source_def)`，另有 `tv_owned_target`、`tv_owned_pack`。layout 需包含非 Copy、构造器和非函数查找事实。[flow](TV_Forward_Owned.thy) 记录输入是否移交、栈上仍待退休的值、堆追加、输出足迹和总单元数。克隆需要独占链，不能套用到 Rc。装箱规则把新地址加入足迹。[退出规则](TV_Owned_Exit.thy) 保留未转交的旧堆，清理原链或把它移交给返回值。当前入口规则面向一个按值参数、一个构造器临时槽的调用。Pack 的构造器加装箱定理由细粒度规则推出。

[布尔模式分派](TV_Forward_Match.thy) 的 tv_match_target 和 tv_match_pair 处理 True、False 两个无守卫字面量臂及任意剩余分支。临时右值需要物化后读取，局部 place 直接读取。case_spec 分别核对额外栈槽数，假设分支表达式保持状态。符号测试还检查了任意尾部不影响返回。

每次搜索限制 120 秒和 120 层，记录 TV_STEP 与 TV_COST。匹配方法的正确性由它实际产生的 Isabelle 定理保证。当前未形式化 ML 搜索算法，也未把任意递归调用作为已证前提。

## 审计

[TV_Certificate](TV_Certificate.thy) 对比独立固定的入口命题，拒绝局部假设、未解除前提与跳过证明。它沿证明依赖遍历，只在调用者事先指定的前端等式处停止，等式本身只容许代码求值。调用者须从受信的任务描述给出期望命题、允许的链接事实和禁用常量，另外校验源码、会话及导入。命名依赖和常量扫描不替代对会话内公理与可执行 ML 代码的审查。

若需输出应用理论中的命名依赖，可设置 tv_dependency_prefixes，值为用空格分隔的定理名前缀。它只扩大日志，检查仍遍历同一份证明依赖。
