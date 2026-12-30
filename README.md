# RustLightAST

Changing the AST, parser or printer? Follow the [pre-PR workflow for contributors and agents](AST_WORKFLOW.md).

On rustlight-theories, the root Cargo package is the Stage 2 optimized
frontend (R1). Normal builds use [src/ast.rs](src/ast.rs) and the matching
[parser](src/parser.rs), [printer](src/printer.rs) and [utilities](src/util.rs).
The independent [Stage 1 seed](stage1/src) (R0) can rebuild the optimizer
from scratch. Both packages use byte-identical AST definitions.
See [EXPORT.md](EXPORT.md) for reproduction, layout and comparison commands.
Use this branch with Isabelle2Rust `main` including the marker class fix.
The [regeneration instructions](EXPORT.md) describe the required backend.
RustLightAST `main` provides the older RustModule API for standalone RustLightOA.

```rust
use isabelle_exported::{Bytes::List, ast::Module, parser::parse_module,
    printer::print_module, util::initial_symtab, RustLight::Option};

let input = List::from_source(b"fn id(x: bool) -> bool { x }");
if let Option::Some((symbols, tree)) = parse_module(initial_symtab(), input) {
    let tree: Module = tree;
    let bytes = print_module(symbols, tree);
}
```

## Where to make changes

The two Rust packages are generated. The Stage 1 translator lives in the
sibling Isabelle2Rust repository under `translate/`. The directory
[stage1/](stage1/) here holds its output for bootstrapping. The default
optimizer in `Isabelle2Rust/optimize/` links the generated root package.

| Task | Start here |
|---|---|
| Change Rust types or syntax | [base](theories/base/), [syntax](theories/syntax/) |
| Change parsing, printing or export | [frontend](theories/frontend/), [round-trip proofs](theories/frontend/parser_correctness/), [export](theories/frontend/export/) |
| Resolve names, check types or evaluate a module | [elab](theories/elab/), [semantics](theories/semantics/) |
| Develop translation validation | [tv](theories/tv/), [automation](theories/tv/automation/), [coverage](theories/tv/coverage/) |
| Inspect build dependencies | [Isabelle sessions](theories/ROOT) |

## RustLight frontend from Isabelle

`theories/syntax/` defines the AST. `theories/frontend/` contains its parser,
printer and export sessions. Both the split and merged exports use BigInt
to preserve integer literals above `u128::MAX` during parsing and printing.
Type checking or evaluation handles range checks.

Run checks from the repository root with Isabelle2025, Rust 1.94.0 and a
sibling `Isabelle2Rust/` checkout. Set `ISABELLE` if the executable is outside
your PATH. The full frontend and semantics checks also read test crates
from `../RustLightOA/tests/fixtures/`.

```sh
python3 experiments/check_new_frontend.py
```

This builds `RustLight_Frontend_Split` into
`theories/frontend/generated/split/export1/`. The driver in
`experiments/frontend_driver/` tests the generated crate and reprints the
corpus twice to check stability and compilation. Add `--stage2` to compare the
optimized frontend on the same inputs. This option requires a `cargo-opt`
with `--analysis-report`. The optional `RustLight_Frontend_Export` session
writes the merged crate to `theories/frontend/generated/export1/`.

The full check reuses the backend's `InfixPrecedence_Test` and `Tuple_Test`
Stage 1 packages or generates them if missing. For the full bootstrap, pair
Isabelle2Rust `main` with RustLightAST `rustlight-theories` and follow
[the release checks](EXPORT.md#verify). To reproduce the older Stage 2
experiment, pair Isabelle2Rust `d7f32a17` with RustLightAST `f15c33a5`.

To use the same parser in a theory, import `RustLight_Syntax.Rust_Import` and
write `rust_import example = "examples/hello.rs"`. A crate directory or a
directory of Rust source files also works. The command defines `example` as a
RustLight crate with a shared symbol table. Paths are relative to the importing
theory. Do a clean Isabelle build when adding or removing files from a
directory import.

## Other checks

| Command | Coverage |
| --- | --- |
| `python3 experiments/export_stage2/check.py` | Export syntax and traversal functions only. Run the same two assertions before and after optimization. |
| `python3 experiments/diff_test/run_diff.py` | Compare evaluation results and panics with rustc. |
| `python3 experiments/elab_diff_test/run_elab_diff.py` | Compare type checking with rustc. |
| `python3 experiments/elab_diff_test/run_resolve_diff.py` | Compare name resolution with rustc. |

The syntax-only experiment uses the same `RustLight_Export_Setup` as the
frontend, including native bytes and 64-bit indices. It writes both crates
under `experiments/export_stage2/target/` in `stage1/export1/` and `stage2/`.
The three differential checks use `RustLight_Semantics`. Its elaboration
tests and the full frontend share `theories/elab/fixtures/bench_l0/`.
