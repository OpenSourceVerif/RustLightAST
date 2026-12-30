# 改了 RustLight AST，怎样验证并提交 PR

**给 Agent 的任务模板**

> 为 RustLight 增加「特性」。最小 Rust 输入为「代码」，预期 AST 为「节点和字段」。请按本页修改 Isabelle 理论并补测试，跑模块往返证明、两阶段导出和正式包复验。通过后汇报改动和证据，准备提交到 `rustlight-theories` 的 PR。

只使用现有 [Rust 前端](../src/) 的下游项目可以直接依赖根包。以下流程用于更改语法、Parser、Printer 或导出规则。按顺序在**同一个 Bash 会话**执行下列命令。失败时先定位原因，在相关步骤通过前不要提交 PR。

**顺序**　改理论和测试 → 验证模块往返定理 → 导出并检查候选包 → 更新两套文件 → 从理论复验 → 提交 PR

## 1. 改理论，给出可检查的例子

从 RustLightAST 的 `rustlight-theories` 创建特性分支。在 [基础类型](../theories/base/) 或 [语法定义](../theories/syntax/RL_Syntax.thy) 修改 AST，按需更新 [Parser](../theories/frontend/parser/Parser.thy)、[Printer](../theories/frontend/printer/Printer.thy)、[证明](../theories/frontend/parser_correctness/) 和受影响的语义。保持已有功能和模块往返主定理的覆盖范围。

在 [tests/rust/frontend.rs](../tests/rust/frontend.rs) 增加最小用例。检查输入能解析到预期节点、打印后能再解析，必要时补非法输入。Stage 2 会原样保留无法解析的片段，所以编译成功还要结合节点断言，才能确认 Parser 读懂了新语法。

## 2. 指定当前工作目录和配套仓库

使用 Isabelle2025、Rust 1.94.0、rustfmt、Python 3 和已缓存的 Cargo 依赖。Isabelle2025 需具备后端要求的只读接口 `Code_Target.get_printings`，见[构建说明](EXPORT.md)。默认三个仓库相邻。进入**正在修改的 RustLightAST**，配套使用 [Isabelle2Rust 的 main](https://github.com/OpenSourceVerif/Isabelle2Rust/tree/main) 和 [RustLightOA 的 main](https://github.com/OpenSourceVerif/RustLightOA/tree/main)。

以下准备命令仅适用于 ZJULab 主工作区。其他机器在当前 RustLightAST 根目录执行第 2 节的下一段命令即可。仓库不相邻时先将 `I2R_BACKEND` 和 `OA_FIXTURES` 设为对应的绝对路径。

~~~bash
cd /data/ljy/Isabelle2Rust-workspace || exit 1
source ./env.sh || exit 1
export no_proxy=localhost,127.0.0.1,::1
export I2R_BACKEND="$PWD/branches/main/Isabelle2Rust"
export OA_FIXTURES="$PWD/RustLightOA/tests/fixtures"
export ISABELLE="$PWD/cache/tv/locked/Isabelle2025/bin/isabelle"
test -x "$ISABELLE" || exit 1
export PATH="$(dirname "$ISABELLE"):$PATH"
cd RustLightAST || exit 1
~~~

显式传入 `--frontend`，确保脚本读取刚修改的工作树。工作区总验收脚本只检查已提交的版本。不要让两个使用相同 Isabelle 缓存的构建同时运行。

~~~bash
set -euo pipefail
unset CARGO_TARGET_DIR
ast=$(git rev-parse --show-toplevel)
cd "$ast"
backend=${I2R_BACKEND:-"$ast/../Isabelle2Rust"}
fixtures=${OA_FIXTURES:-"$ast/../RustLightOA/tests/fixtures"}
test -f "$backend/scripts/bootstrap-stage2.py"
test -d "$fixtures"
mkdir -p "$ast/../runs"
run=$(mktemp -d "$ast/../runs/ast-pr.XXXXXXXX")
echo "$run"
git status --short --branch
git -C "$backend" status --short --branch
git -C "$fixtures" status --short --branch
for repo in "$ast" "$backend" "$fixtures"; do
  git -C "$repo" rev-parse HEAD
done | tee "$run/revisions.txt"
isabelle version
cargo +1.94.0 --version
rustfmt +1.94.0 --version
bootstrap() {
  python3 "$backend/scripts/bootstrap-stage2.py" "$@" \
    --frontend "$ast" --fixtures "$fixtures" --from-theories
}
generated=(unoptimized/src unoptimized/{Cargo.toml,Cargo.lock,SHA256SUMS,ORIGIN.tsv}
           src Cargo.toml Cargo.lock SHA256SUMS)
guard_outputs() {
  local changes
  changes=$(git status --porcelain -uall -- "${generated[@]}") || return 1
  if [[ -n "$changes" ]]; then
    printf '请先核对已有的导出改动，未覆盖文件。\n%s\n' "$changes" >&2
    return 1
  fi
}
guard_outputs
~~~

核对上面打印的分支、提交和改动。Agent 若分多次启动 shell，请保持同一工作目录，记录并复用 `run` 和环境变量，恢复函数定义。若依赖仓库也需要适配新节点，先完成配套修改，在 PR 中列出关联版本。

## 3. 先证明，再生成两份候选源码

~~~bash
isabelle build -b -d "$backend" -d theories RustLight_Subtraction_Check 2>&1 | tee "$run/proof.log"
bootstrap "$run/candidate" --candidate 2>&1 | tee "$run/candidate.log"
test -s "$run/candidate/verified.json"
r0="$run/candidate/export"
r1="$run/candidate/O1/RustLightAST"
cmp "$r0/src/ast.rs" "$r1/src/ast.rs"
git diff --no-index --stat unoptimized/src "$r0/src" || test $? -eq 1
git diff --no-index --stat src "$r1/src" || test $? -eq 1
~~~

[会话配置](../theories/ROOT) 中的 `RustLight_Subtraction_Check` 经 [Subtraction_Correctness](../theories/frontend/parser_correctness/subtraction/Subtraction_Correctness.thy) 导入 [Roundtrip_Module](../theories/frontend/parser_correctness/modules/Roundtrip_Module.thy)。它检查 `parser_printer_module_roundtrip`，即成功解析的模块打印后能再解析回相同 AST。Rust 导出和优化由后续测试检查。

[自举脚本](https://github.com/OpenSourceVerif/Isabelle2Rust/blob/main/scripts/bootstrap-stage2.py) 会从当前理论生成两份候选源码。检查差异符合预期，尤其确认新节点出现在两份 `ast.rs` 中，查看 `$run/candidate/R0-tests.log` 和 `R1-tests.log` 中的新增测试。用 `rustc` 或 `cargo check` 编译新特性的完整打印样例。若改动涉及语义，另跑对应的 Isabelle 会话，例如 `RustLight_Semantics_Tests`、`RustLight_TV_Tests`。

## 4. 更新生成文件并复验

| 候选目录 | 仓库目标 | 用途 |
|---|---|---|
| `$run/candidate/export` | `unoptimized/` | 未优化的前端 R0，保留来源映射 |
| `$run/candidate/O1/RustLightAST` | 仓库根目录 | 优化后的正式前端 R1 |

只复制下列生成文件。保留仓库的测试、工具和理论。若提示已有改动，先核对归属并保留原工作。若生成器移除了文件，逐项核对差异后处理过期的生成文件。

~~~bash
guard_outputs
cp -R "$r0/src" "$r0"/{Cargo.toml,Cargo.lock,SHA256SUMS,ORIGIN.tsv} unoptimized/
cp -R "$r1/src" "$r1"/{Cargo.toml,Cargo.lock,SHA256SUMS} ./
(cd unoptimized && shasum -a 256 -c SHA256SUMS)
shasum -a 256 -c SHA256SUMS
cmp unoptimized/src/ast.rs src/ast.rs
bootstrap "$run/check" 2>&1 | tee "$run/check.log"
python3 - "$run/check/verified.json" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    result = json.load(f)
if not (result["from_theories"] and result["published_checked"]):
    sys.exit("未完成从理论到正式包的验证")
print("PASS", len(result["cases"]), "packages")
PY
git status --short
git diff HEAD --stat
~~~

第二次执行省略 `--candidate`，会从理论重新导出并逐份比对仓库中的正式版本。若验证失败，检查 `$run/check/` 下失败步骤的日志。若修正了理论或代码，重新验证，使用新的运行目录并先核对上次留下的生成改动。

## 5. 提交前检查

- 证明确实通过，新增样例覆盖预期节点，打印的 Rust 样例可编译。两份 AST 逐字节一致。
- `$run/check/verified.json` 的 `from_theories` 和 `published_checked` 都为 `true`。仅有候选目录的 PASS 还不足以提交。
- 将理论、证明、测试、两阶段生成差异和校验清单放入同一个 RustLightAST PR。不要提交构建缓存或运行目录。按授权向 `rustlight-theories` 提交 PR。
- PR 说明写明特性、最小样例、配套提交号、证明结果和通过的样例包数。附上必要日志摘要，不依赖审阅者访问你的本地路径。
