# Unoptimized RustLight frontend

This package (R0) is the direct, grouped Rust export of the
[Isabelle theories](../theories/). The first optimizer builds against R0 and
optimizes it to produce the [root package](../src/) (R1). An optimizer built
against R1 must reproduce R1.

The [Stage 1 translator](https://github.com/OpenSourceVerif/Isabelle2Rust/tree/0d61407d631843e3196d7eaf6c4db237f3bcec4d/translate)
lives in Isabelle2Rust. Its [bootstrap script](https://github.com/OpenSourceVerif/Isabelle2Rust/blob/0d61407d631843e3196d7eaf6c4db237f3bcec4d/scripts/bootstrap-stage2.py)
reads R0 through the relative link `stage1 -> unoptimized` at the repository root.

Regenerate both packages together with the [release checks](../docs/EXPORT.md).
Keep [source byte ranges](ORIGIN.tsv), [checksums](SHA256SUMS) and Cargo
files with the direct export. The bootstrap script copies the shared Rust
tests from [tests/](../tests/) into its isolated builds of R0 and R1.
