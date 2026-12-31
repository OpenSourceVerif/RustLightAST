#!/usr/bin/env bash
# Run from any directory, after loading the project Isabelle/Rust toolchain.
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
here=$(dirname "$(realpath "$0")")
repo=$(realpath "$here/../..")
base=$(realpath "$repo/..")
if [[ $# -lt 1 || $# -gt 2 ]]; then
    echo "usage: $0 NEW_OUTPUT_DIR [ORIGINAL_CRATE_DIRECTORY]" >&2
    exit 2
fi
out=$(realpath -m "$1")
mkdir "$out"
corpus=()
if [[ $# == 2 ]]; then
    original=$(realpath "$2")
    ln -s "$original" "$out/originals"
    corpus+=("$original")
fi
cd "$out"
{
    date -Is
    rustc -vV
    isabelle version
    for dir in "$repo" "$base/Isabelle2Rust"; do
        if git -C "$dir" rev-parse --is-inside-work-tree >/dev/null 2>&1; then
            git -C "$dir" rev-parse HEAD
            git -C "$dir" status --short --branch
        fi
    done
} > versions.txt
(cd "$repo" && find theories tests/isabelle tests/fixtures experiments/semantic_validation -type f \( -name '*.thy' -o -name '*.rs' -o -name '*.py' -o -name '*.ML' -o -name 'ROOT' -o -name '*.sh' \) -print0 |
  sort -z | xargs -0 sha256sum) > sources.sha256
python3 "$here/prepare.py" "$out/suite" "${corpus[@]}"
python3 "$here/native.py" "$out/suite"
dirs=(-d "$base/Isabelle2Rust" -d "$repo/theories" -o quick_and_dirty=false -o threads=6)
isabelle build -b "${dirs[@]}" RustLight_TV_Tests > build.log 2>&1 || { tail -30 build.log; exit 1; }
function run_theory {
    cp "$here/$1.thy" .
    isabelle process -l RustLight_Semantics "${dirs[@]}" -T "$1" > "$1.log" 2>&1 || { tail -24 "$1.log"; exit 1; }
}
run_theory Compare
run_theory Controls
if [[ $# == 2 ]]; then run_theory Screen; fi
(cd suite && sha256sum -c inputs.sha256) > inputs.check
python3 "$here/report.py" "$out" | tee summary.txt
