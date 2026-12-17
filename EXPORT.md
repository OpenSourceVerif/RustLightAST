# Stage 1 frontend

The root package on rustlight-theories is the grouped Isabelle export. The previous
rustlightast / RustModule package remains on main (897fec3). Use that checkout with
Isabelle2Rust/main and RustLightOA/main. Use this checkout with Isabelle2Rust/refactor/stage2.

Reproduce from RustLightAST with a sibling Isabelle2Rust and Rust 1.94.0.
The input theories are from 5426dea. The Rust backend in 8a0722a, 26ee06b and
0e00c20 has the same translate tree (8095e0c358bd759fc5e8784feafff8369ac8f496).

```sh
python3 tools/export_frontend.py
python3 tools/check_driver.py
cargo +1.94.0 test --locked
isabelle build -b -d ../Isabelle2Rust -d theories RustLight_Subtraction_Check
```

Isabelle2025 exports RustLight_Frontend_Split once. The syntax-aware layout tool
groups items into ast (definitions), util (operations and impls), parser,
printer and runtime. The three raw modules keep their original bytes under
src/runtime. ORIGIN.tsv records source byte intervals before qualification of
Set::member. SHA256SUMS covers published files. Use --output NEW_DIRECTORY to
stage an upgrade. Verify before replacing the generated package. The split
driver still tests the original theory layout. To compare both packages, run

```sh
python3 tools/compare_frontends.py theories/frontend/generated/split/export1 . /tmp/check-layout ../RustLightOA/tests/fixtures/*
```

This instrumentation adds Debug only to temporary copies and enumerates list
elements independently of internal storage. The module roundtrip proof covers
the Isabelle frontend. Packaging, translations and optimizer rewrites have
separate executable checks. Never overwrite src with a Stage 2 result.
