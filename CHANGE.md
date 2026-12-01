# RustLight change history

## 2026-12-02 — Stage 1 frontend equations

The baseline is RustLightAST `bef9e32` with Isabelle2Rust `6e0babb`.
The matching backend patch was also published on main (`550f7ad`), dev
(`066a5d2`) and afp (`0b8412e`).

Classify a singleton type path by its spelling and handle qualified paths
separately. Recognize leading inner allow attributes with early exits and
retain the original suffix on failure. Print each binary operator by direct
dispatch and derive the parser lookup table from the same spelling and
precedence. Isabelle checks the read/write inverse for all 18 operators.
Frontend_Test also checks type classification and retained attribute suffixes.

| Stage 1 generated Rust | Baseline | After |
| --- | ---: | ---: |
| RustLight.rs bytes | 3,177,571 | 905,028 |
| Type classification, including helpers, lines | 19,368 | 140 |
| Inner lint handling, including helper, lines | 1,314 | 49 |
| equal_bop lines | 329 | 0 |

Acceptance used Isabelle2025 and Rust 1.94.0 from the repository root.

```sh
isabelle build -d ../Isabelle2Rust -d theories RustLight_Syntax RustLight_Semantics RustLight_TV
python3 experiments/check_new_frontend.py --stage2
python3 prototype/check_frontend.py
cargo +1.94.0 test --all-targets --locked
```

All four commands passed. Both frontend entry points exported Stage 1,
optimized the generated frontend, round-tripped and compiled 19 files from
seven packages. The two stages produced identical output and all 19 printed
files also matched their pre-change SHA-256 digests.
