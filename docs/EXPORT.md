# RustLight frontend release

For changes to the Isabelle theories, use the [AST and parser/printer PR workflow](AST_WORKFLOW.md) to verify your working tree before publishing.

Use RustLightAST/rustlight-theories beside Isabelle2Rust/main and RustLightOA/main.
The backend must preserve HOL instances for classes without methods.
In both generated packages, `Power` is implemented for `num_bigint::BigInt`.
For the previous blanket implementation, pair Isabelle2Rust `1b0a2598`
with RustLightAST `98926237`.
The bootstrap uses RustLightOA `cfe14e40` for its test fixtures.
The backend requires Isabelle2025 with the read-only `Code_Target.get_printings`
interface described in the [backend setup](https://github.com/OpenSourceVerif/Isabelle2Rust/tree/main#1-environment).
The old hand-written RustModule API lives on
RustLightAST/main for the baseline optimizer and standalone RustLightOA.

| Path | Purpose |
|---|---|
| [src](../src) | R1, the optimized frontend used by the root Cargo package and the default Stage 2 build |
| [unoptimized/src](../unoptimized/src) | R0, the direct grouped Isabelle export used to build the first optimizer |
| [unoptimized/ORIGIN.tsv](../unoptimized/ORIGIN.tsv) | Byte ranges in the split Stage 1 output before grouping and qualification |
| [SHA256SUMS](../SHA256SUMS) and [unoptimized/SHA256SUMS](../unoptimized/SHA256SUMS) | Separate manifests for the two packages, including their Cargo locks |

Use `unoptimized/` for updates. The relative link `stage1` points to
this directory for the frozen Isabelle2Rust `0d61407d` bootstrap and
Makefile. Preserve symbolic links when copying the checkout.

The root [ast.rs](../src/ast.rs) and [seed AST](../unoptimized/src/ast.rs) are identical.
Change the theories and regenerate both packages together. The bootstrap preserves
the AST file, module exports, the four raw runtime modules and public function
signatures. The optimized parser, printer and utilities are generated Rust.

Stage 2 runs rustfmt from the pinned Rust 1.94.0 toolchain on each contiguous
group of printed items. Unparsed fragments and raw modules bypass formatting.
The bootstrap restores the seed AST verbatim. Run the bootstrap to update R1
and its hashes together. Formatting the entire crate separately would also
rewrite protected files.

## Verify

Run from RustLightAST with Isabelle2025, Rust 1.94.0 with rustfmt and cached Cargo dependencies.
Use a separate Cargo target for each crate. The two packages have the same name
and version. The following directory names under the temporary directory must be new.

~~~sh
unset CARGO_TARGET_DIR
work=$(mktemp -d)
shasum -a 256 -c SHA256SUMS
(cd unoptimized && shasum -a 256 -c SHA256SUMS)
cmp src/ast.rs unoptimized/src/ast.rs
cargo +1.94.0 test --locked
python3 tools/frontend/check_driver.py
make -C ../Isabelle2Rust/optimize bootstrap WORK="$work/replay"
~~~

For a full rebuild starting from the theories, use this target instead of bootstrap.

~~~sh
make -C ../Isabelle2Rust/optimize bootstrap-from-theories WORK="$work/full"
~~~

The full check exports RustLight_Frontend_Split, groups the symbols with
tools/export/frontend-layout, checks the fresh output against unoptimized/, then builds
O0 with that fresh seed. O0 generates R1. O1 links R1 and must reproduce R1
when given the original R0. O1 also processes the optimizer sources to build
a separate O2. O2 must replay R1 too. verified.json is written only after
the paired tests pass. The default build compiles the maintained optimizer
sources against R1, the O1 pairing. Performance measurements are independent.

## Update a release

~~~sh
python3 ../Isabelle2Rust/scripts/bootstrap-stage2.py "$work/new" --from-theories --candidate
~~~

A candidate build only reads the theories, tools, shared tests, the seed lockfile
and the paired repositories. It can run without either checked-in src tree.
Inspect verified.json, the comparison logs and diffs first. Publish the generated
Cargo.toml, Cargo.lock, SHA256SUMS and src/ from export/ to unoptimized/ along with
ORIGIN.tsv. Publish the same four entries from O1/RustLightAST/ to the root.
Keep the shared tests under tests/. Then repeat the full verification without
--candidate and commit both exports together. The script never overwrites a checkout.

For an unoptimized frontend check alone use python3 tools/export/export_frontend.py. Its --output
option creates a seed in a new directory. For the Isabelle module roundtrip
proof run isabelle build -b -d ../Isabelle2Rust -d theories RustLight_Subtraction_Check.
Packaging, Rust translation and optimizer rewrites have separate executable checks.
