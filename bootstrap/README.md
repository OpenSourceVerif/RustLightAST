# Bootstrap seed

[seed/](seed/) is the Rust frontend exported directly from the Isabelle
[theories](../theories/). It makes it possible to rebuild the optimized
frontend from scratch.

1. Build the first optimizer against this seed (R0).
2. Run it on R0 to produce the frontend in [src/](../src/) (R1).
3. Build the default optimizer against R1 and check that it reproduces R1.

The Stage 1 translator lives in the sibling Isabelle2Rust repository.
Its [pinned bootstrap script](https://github.com/OpenSourceVerif/Isabelle2Rust/blob/0d61407d631843e3196d7eaf6c4db237f3bcec4d/scripts/bootstrap-stage2.py)
reads this package through the relative symlink `stage1` at the repository root.

Regenerate both Rust packages together using [the release checks](../EXPORT.md).
Keep [the byte ranges](seed/ORIGIN.tsv), [checksums](seed/SHA256SUMS) and
Cargo files with the seed.
