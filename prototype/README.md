# Export RustLight and run Stage-2

From the repository root, run `./prototype/check.sh`. Set `ISABELLE` to the
Isabelle2025 executable if it is outside your PATH. The check uses Rust 1.94.0
and sibling checkouts of Isabelle2Rust and RustLightOA.

The entry point exports the parser and printer defined in `theories/frontend/`
over the AST in `theories/syntax/RL_Syntax.thy`. It runs Isabelle2Rust’s
`cargo-opt` on the resulting Rust crate and compares both versions on the
Phase 2 corpus. The Stage-1 crate is in `theories/frontend/generated/export1/`.

To inspect both generated crates for the smaller syntax-only experiment, run
`python3 prototype/check.py`. Its export theory imports the same syntax and
adds two executable assertions. The crates are written to
`prototype/target/stage1/export1/` and `prototype/target/stage2/`.
