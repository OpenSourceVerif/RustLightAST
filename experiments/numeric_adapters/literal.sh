#!/usr/bin/env bash
set -euo pipefail
here=$(dirname "$(realpath "$0")")
repo=$(realpath "$here/../..")
export LITERAL_DIR=$(realpath -m "$2")
mkdir "$LITERAL_DIR"
ln -s "$(realpath "$1")" "$LITERAL_DIR/original"
cd "$LITERAL_DIR"
cp -R -L original/src original/Cargo.{toml,lock} .
cp "$here/literal.rs" src/main.rs
python3 -B - <<'PY' >input
for case in [[], [0], list(b"fun"), [0, 1, 2, 127, 128, 255], list(bytes(range(256)))]:
    print(*case)
PY
cargo run --quiet --locked --offline <input >expected
cmp original/src/HolP1.rs src/HolP1.rs
cd "$here"
"${ISABELLE:-isabelle}" process -d "$repo/../Isabelle2Rust" -d "$repo/theories" -l RustLight_Semantics \
  -o quick_and_dirty=false -o threads=4 -T Check_Literal
cmp "$LITERAL_DIR/expected" "$LITERAL_DIR/observed"
