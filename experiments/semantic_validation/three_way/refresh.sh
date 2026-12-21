#!/usr/bin/env bash
# Re-run O1 only for Stage 2 borrowed APIs which need the regenerated frontend.
set -euo pipefail
stage2=$1
repo=$2
mkdir -p rebuild/Isabelle2Rust/optimize
cp -r "$stage2/optimize/src" "$stage2/optimize/Cargo.toml" "$stage2/optimize/Cargo.lock" rebuild/Isabelle2Rust/optimize/
ln -s "$(realpath "$repo")" rebuild/RustLightAST
export CARGO_TARGET_DIR="$PWD/rebuild/build"
cargo build --release --locked --offline -j 5 --manifest-path rebuild/Isabelle2Rust/optimize/Cargo.toml --bin cargo-opt >rebuild/build.log 2>&1
mkdir rebuild/inputs
while read -r d; do
    [[ "$d" == *_s1 ]] || continue
    ln -s "$(realpath "aliases/$d")" "rebuild/inputs/$d"
    "$CARGO_TARGET_DIR/release/cargo-opt" "$(realpath "aliases/$d")" \
       --out-dir "$PWD/rebuild/inputs/${d%_s1}_s2" >"rebuild/$d.log" 2>&1
done < borrowed/suite/manifest
mv borrowed rebuild/before
mkdir borrowed
python3 "$repo/experiments/generated_semantics/borrowed.py" rebuild/inputs borrowed/suite
cp rebuild/before/cases.tsv borrowed/
(cd borrowed/suite; find . -type f -name '*.rs' -printf '%P\n' | LC_ALL=C sort | xargs sha256sum >inputs.sha256)
