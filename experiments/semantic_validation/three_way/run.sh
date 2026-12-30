#!/usr/bin/env bash
# Run on ZJULab with the workspace environment loaded and a fresh output path.
set -euo pipefail
unset PYTHONOPTIMIZE
if [[ $# != 2 ]]; then
    echo "usage: $0 NEW_OUTPUT_DIR STAGE2_ISABELLE2RUST_DIR" >&2
    exit 2
fi
here=$(dirname "$(realpath "$0")")
repo=$(realpath "$here/../../..")
stage1=$(realpath "$repo/../Isabelle2Rust")
stage2=$(realpath "$2")
out=$(realpath -m "$1")
mkdir "$out"
cd "$out"
ln -s "$repo" RustLightAST
ln -s "$stage1" Isabelle2Rust
cp "$here"/*.py "$here"/{driver.rs,indexed.rs,refresh.sh} .
cp -r "$here/gen" gen
cp "$repo"/theories/frontend/export/*.thy gen/
export USER_HOME="$out/iso" TKROOT="$out" PYTHONDONTWRITEBYTECODE=1
mkdir "$USER_HOME"
case "${LISTS:-blocks}" in
    blocks) python3 index.py ;;
    plain) ;;
    *) echo "LISTS must be plain or blocks" >&2; exit 2 ;;
esac
args=(-o quick_and_dirty=false -o threads=6 -d "$stage1" -d "$repo/theories")
{
    date -Is
    echo "List backend ${LISTS:-blocks}"
    isabelle version
    rustc -vV
    for d in "$repo" "$stage1" "$stage2" "$stage2/../RustLightAST"; do
        git -C "$d" rev-parse HEAD
        git -C "$d" status --short --branch
    done
} > versions.txt
isabelle build -b "${args[@]}" RustLight_TV_Tests >checkprops.log 2>&1
isabelle build_log -v RustLight_TV_Tests | grep -F 'TV proof checks passed:' >proof-audit.txt
isabelle build -e "${args[@]}" -D gen >export.log 2>&1
cp driver.rs generated/export1/src/main.rs
cp "$here/validation.lock" generated/export1/Cargo.lock
(
    export RUST_MIN_STACK=67108864 CARGO_TARGET_DIR="$out/cargo"
    export CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_DEV_OPT_LEVEL=3 CARGO_PROFILE_DEV_CODEGEN_UNITS=128
    cargo build --locked --offline --manifest-path generated/export1/Cargo.toml
    if [[ "${LISTS:-blocks}" == blocks ]]; then
        mkdir -p generated/export1/tests
        cp "$here/list_adapter.rs" generated/export1/tests/
        cargo test --locked --offline --manifest-path generated/export1/Cargo.toml --test list_adapter
    fi
) >binary.log 2>&1
(
    cd "$stage2/optimize"
    CARGO_TARGET_DIR="$out/cargo-opt" cargo build --release --locked --offline --bin cargo-opt -j 5
) >optimizer.log 2>&1
python3 sweep.py
isabelle build -e -j 3 -o threads=4 -o quick_and_dirty=false -d "$stage1" \
    -D wide/example -D wide/unit -D wide/fpp -D wide/regression >wide/build.log 2>&1
python3 getpairs.py cargo-opt/release/cargo-opt
python3 parse.py
python3 broad.py >broad.log
mkdir pairs
for p in allpairs/fpp_*_export1_stage?; do
    x=${p#allpairs/fpp_}
    ln -s "../$p" "pairs/${x/_export1/}"
done
python3 matrix.py pairs m1
python3 matrix.py pairs more --extra
python3 targeted.py
python3 structure.py
python3 replay.py
python3 interfaces.py
bash refresh.sh "$stage2" "$repo"
mkdir parse_cfg/originals
cp parse/Screen.thy parse_cfg/
while read -r d; do
    mkdir "parse_cfg/originals/$d"
    ln -s "$out/parse_cfg/suite/$d" "parse_cfg/originals/$d/src"
done < parse_cfg/suite/manifest
for batch in parse parse_cfg; do
    (cd "$batch"; isabelle process -l RustLight_Semantics "${args[@]}" -T Screen >screen.log 2>&1)
done
for batch in parse parse_cfg broad_cfg m1 more targeted structure interface interface_cfg borrowed broad deeper ceiling; do
    if [[ -f "$batch/cases.tsv" ]]; then
        (cd "$batch/suite"; sha256sum --check --quiet inputs.sha256)
        python3 native45.py "$batch"
    fi
    fuel=512
    if [[ "$batch" == deeper ]]; then fuel=2048; fi
    if [[ "$batch" == ceiling ]]; then fuel=8192; fi
    python3 engines.py "$batch" cargo/debug/isabelle_exported --split 4 --jobs 8 \
        --fuel "$fuel" >"$batch/engines.log" 2>&1
done
python3 test_report.py
python3 test_observers.py
python3 report.py
