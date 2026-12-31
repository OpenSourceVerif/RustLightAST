#!/usr/bin/env bash
# Re-evaluate the frozen inputs. No network, optimizer or old results required.
set -euo pipefail
unset PYTHONOPTIMIZE
[[ $# == 2 ]] || { echo "usage: $0 INPUTS.tar.gz NEW_OUTPUT_DIR" >&2; exit 2; }
here=$(dirname "$(realpath "$0")")
repo=$(realpath "$here/../../..")
h="$here/../three_way"
source_tree=$(realpath "$repo/../Isabelle2Rust")
archive=$(realpath "$1")
out=$(realpath -m "$2")
mkdir "$out"
cd "$out"
tar -xzf "$archive"
ln -s "$repo" RustLightAST
ln -s "$source_tree" Isabelle2Rust
mkdir -p iso gen exp
cp "$h"/{engines.py,native45.py,report.py,index.py,indexed.rs,driver.rs} .
cp "$here"/{verify.py,witness.py,Recursion_Control.thy} .
cp "$here"/{measure.py,alloc.rs} exp/
cp "$h"/gen/* "$repo"/theories/frontend/export/*.thy gen/
export USER_HOME="$PWD/iso" TKROOT="$PWD" PYTHONDONTWRITEBYTECODE=1
args=(-d "$source_tree" -d "$repo/theories" -o quick_and_dirty=false -o threads=6)
isabelle build -b "${args[@]}" RustLight_TV_Tests >build.log 2>&1
isabelle build_log -v RustLight_TV_Tests | grep 'TV proof checks passed:' >audit.txt
isabelle process -l HOL -T Recursion_Control >prefix/proof.log 2>&1
for dir in stockenv originals; do
    (cd "$dir" && isabelle process -l RustLight_Semantics "${args[@]}" -T Inspect >inspect.log 2>&1)
    python3 witness.py "$dir"
done
python3 index.py
isabelle build -e "${args[@]}" -D gen >export.log 2>&1
cp driver.rs generated/export1/src/main.rs
cp "$h/validation.lock" generated/export1/Cargo.lock
mkdir -p generated/export1/tests
cp "$h/list_adapter.rs" generated/export1/tests/
export CARGO_TARGET_DIR="$out/cargo" CARGO_PROFILE_DEV_DEBUG=0
export CARGO_PROFILE_DEV_OPT_LEVEL=3 CARGO_PROFILE_DEV_CODEGEN_UNITS=128
RUST_MIN_STACK=67108864 cargo test --locked --offline --manifest-path generated/export1/Cargo.toml --test list_adapter >binary.log 2>&1
run_batch() {
    local batch=$1 fuel=$2
    if [[ -f "$batch/cases.tsv" || $batch == panic ]]; then
        python3 native45.py "$batch" >"$batch/native.log" 2>&1
    fi
    python3 engines.py "$batch" cargo/debug/isabelle_exported --fuel "$fuel" --split 4 --jobs 6 >"$batch/engines.log" 2>&1
}
for b in parse parse_cfg broad broad_cfg m1 more targeted structure interface interface_cfg borrowed; do
    run_batch "rerun/$b" 512
done
run_batch rerun/deeper 2048
run_batch rerun/ceiling 8192
(cd rerun && python3 ../report.py >stats)
for b in panic ground probes; do run_batch "$b" 512; done
for b in panic ground; do python3 exp/measure.py "$b"; done
run_batch prefix 2048
for b in extra fields deep; do run_batch "$b" 1024; done
for b in deep_retry chunks; do run_batch "$b" 8192; done
python3 "$here/measure_extra.py"
python3 verify.py
