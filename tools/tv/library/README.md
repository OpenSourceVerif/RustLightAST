# Check the common TV library

Use the same trusted inputs and project build of Isabelle2025 as the
[P4 generator](../goals/). Run from the RustLightAST root. The library has
no dependency on this replay driver, the corpus, or the regression sessions.

## Audit the parent heap

Set `OUT` to a new absolute output directory. Use an isolated Isabelle home
with the paired backend and the project's dependencies.

```sh
mkdir "$OUT"
isabelle build -b -d ../Isabelle2Rust -d theories -o quick_and_dirty=false RustLight_TV_Library_Tests
export P5_RULES="$OUT/library.tsv"
isabelle process -d ../Isabelle2Rust -d theories -l RustLight_TV_Library_Tests -e 'Context.setmp_generic_context (SOME (Context.Theory (Thy_Info.get_theory "RustLight_TV_Library_Tests.TV_Library_Test"))) (ML_Context.eval_source ML_Compiler.flags) (Input.string "TV_Library_Audit.write (Path.explode (getenv \"P5_RULES\"))")'
python3 -B tools/tv/library/catalog.py "$P5_RULES" "$OUT/catalog"
python3 -B -m unittest discover -s tests/tv
```

[The audit](../../../tests/isabelle/library/audit.ML) reads the named collections
directly from the production heap and records the first named parents of each
fact. It follows the entire proof graph for oracle and theory checks.
`library.tsv.origins` lists the reached theories. The textual declaration
index covers named commands in the TV and semantics directories. It is useful
for navigation. Only `facts.tsv` lists registered, audited facts. One
declaration may contribute several facts or none.

## Replay an existing P4 archive

Set `P4` to the original absolute directory containing `source`, `verified`
and `audit`. Keep all referenced Rust packages and source paths available.
Build fresh child heaps without changing the original session or loading tests.

```sh
mkdir -p "$OUT/session/named"
cp -R "$P4/source/candidates" "$OUT/session/"
{
  echo "session P5Replay in \"$PWD/tools/tv/library\" = RustLight_TV_Library +"
  echo '  options [timeout = 600, quick_and_dirty = false]'
  echo '  theories TV_Replay'
  sed 's/= RustLight_TV_Numeric +/= P5Replay +/' "$P4/source/ROOT"
} > "$OUT/session/ROOT"
isabelle build -b -d ../Isabelle2Rust -d theories -D "$OUT/session" -o quick_and_dirty=false
python3 -B tools/tv/library/replay.py "$P4" "$OUT/session" "$OUT/replay" --jobs 4
python3 -B tools/tv/library/report.py "$OUT/catalog" "$P4" "$OUT/replay" "$OUT/report"
```

Each paired record runs in a new Isabelle process. `--only` accepts record
names for diagnosis. Use the full corpus for the final report. The input
checks cover the generator lock, indices, complete scope trees, and both
stored hashes of the uncompressed terms. The driver reconstructs the source
context and defines the library from its Rust files. It certifies all
components and checks constant types against their declaration constraints.

For R, T and S, the first applicable entry theorem must leave the original
conclusion unchanged and at least one premise open. Other components retain
their original scope and receive no tactic. `sort_boundary` records an
invalid constant instantiation, including those inside a sealed family.
A missing rule for an otherwise conforming judgment fails the replay.
`export_failed` preserves P4's upstream exclusions. Successful execution
means the ledger was reconciled. None of these states grants proof credit.

The report checks the actual rule name against the audited collection for
each judgment and accounts for every source occurrence, including repeated
exports. It keeps source dependency holds separate from rule applicability.
Use the [library guide](../../../theories/tv/library/) to interpret the premises.
