# 第三层的表示推导、有限归纳和固定分解实验

在工作区加载环境后构建会话。

~~~bash
isabelle build -b -d Isabelle2Rust -d RustLightAST/theories -o threads=4 RustLight_TV_Automation RustLight_TV_RWP
~~~

[TV_Automation_Test](TV_Automation_Test.thy) 使用独立 Rust 样例，覆盖泛型递归枚举、缺失分支报告和同目标的两种证明方向。方法都生成 Isabelle 证明。

## 从数据类型到资源定理

[TV_Derive_Link](TV_Derive_Link.thy) 的 setup 接收环境、模块名和按字段依赖排序的表示名与 HOL 类型。它由 HOL 数据类型名生成 Rust 类型名候选，保留构造器名，在符号表中查路径，核对 check_definitions、构造器顺序、实参化后的字段和结果类型。enum_layout 只接受无字段或元组变体，直接递归字段要求唯一 Box。类型实参必须具体，非递归字段需有已登记的表示，当前初始库只有 bool。每份理论调用一次，保存 verified_layout 作为独立的前端求值边界。名字或类型不匹配时保留失败。

[TV_Derive](TV_Derive.thy) 用 Isabelle datatype 提供的递归器构造表示，调用结构归纳，用递归方程、各字段的 exclusive_shape、ctor_exclusive 与 box_exclusive 求解。每个类型得到表示定义与后缀为 _exclusive 的引理，推导禁用额外 oracle。布局检查和资源定理分开记录。资源定理只保证该表示下的良构性、保持、克隆和释放。合法调用的覆盖、公开出口和执行结果还须另证。

## 有限归纳和缺口

[TV_Cases](TV_Cases.thy) 用已提供的归纳规则、已证明的局部推导和化简等式。tv_induct 依次检查候选的参数数量、类型和不变量末尾的不同自由变量。每个分支只允许从假设或登记的等式关闭局部前提。限时 120 秒，目标须全部解决。tv_induct_gaps 保留第一次适用分解中的所有未解目标，并输出类型、假设、构造器和候选规则。tv_cases 与 tv_residuals 适用于已完成归纳拆分的目标。

若提供了逐题不变量、归纳规则或分支推导，实验须记录辅助来源。方法不认证检索库的来源，最终入口仍应独立运行 TV_Certificate.check。

## 固定分解对照

[TV_Fixed](TV_Fixed.thy) 在布尔子语言中先建立同一前序分解，再用 fixed_fwd 或 fixed_wp 消费。两条路径应逐项比较 PLAN、目标与规则数量。BODY 以微秒记分解后的证明时间，TV_COST 以秒记方法用时，NODE 报告该步开始时的子目标大小。两种路径都要求两个分支的证明。执行时仍依照短路语义。

[TV_Fixed_WP](TV_Fixed_WP.thy) 用后续条件表达固定内存下的布尔求值，由同一组已证明的语义规则导出。该实验与旧 rvcg 独立。
