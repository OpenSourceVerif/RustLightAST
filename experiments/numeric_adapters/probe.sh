#!/usr/bin/env bash
set -euo pipefail
here=$(dirname "$(realpath "$0")")
repo=$(realpath "$here/../..")
dst=$(realpath -m "$2")
native=$(realpath "$1")
python3 -B "$here/cases.py" "$native" "$dst"
cd "$here"
export NUMERIC_GRID="$native/grid.tsv" NUMERIC_OUT="$dst/model.tsv"
export BODY_LIST="$dst/jobs.tsv" BODY_OUT="$dst/bodies.tsv"
"${ISABELLE:-isabelle}" process -d "$repo/../Isabelle2Rust" -d "$repo/theories" -l RustLight_TV_Numeric \
  -o quick_and_dirty=false -o threads=6 -T Compare_Numeric -T Check_Bodies
cmp "$dst/model.tsv" "$native/stage1.tsv"
cmp "$dst/model.tsv" "$native/stage2.tsv"
python3 -B "$here/audit.py" "$native" "$dst"
