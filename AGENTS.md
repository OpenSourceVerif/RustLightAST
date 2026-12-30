# RustLightAST 开发约定

下游开发直接使用根包 [src/](src/)。这里的 AST、Parser 和 Printer 都是生成文件。需要补充语法时，先修改 Isabelle 理论。

**只要改动会影响 AST、解析、打印或导出，就在提交 PR 前按 [AST_WORKFLOW.md](AST_WORKFLOW.md) 执行全部步骤。**

1. 说明新增特性，提供一段最小 Rust 输入和预期 AST，并补对应测试。按需修改理论、解析器、打印器和证明。
2. 验证当前工作目录里的模块往返定理。由同一目录导出 Stage 1 和 Stage 2，对比、更新并重新核对两份源码。保留已有未提交改动。
3. 同一份 RustLightAST PR 包含理论、证明、测试和对应生成文件。汇报验证结果和依赖版本。只有获得授权后才推送或创建 PR。

不要手改 `bootstrap/seed/src/`、`src/` 或校验值，不要通过削弱定理、跳过失败样例或保留未解析原文来让新特性通过。
