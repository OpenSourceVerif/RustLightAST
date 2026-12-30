# Translation validation driver

For paired corpus runs, see the [P4 obligation generator](goals/).
It consumes the release ledger and P3 handoff independently of these Make targets.
The [library audit and replay](library/) reads its existing archives, checks
declaration constraints and tests the entry rules on both translations. The [deterministic engine](engine/)
checks real call paths, composes symbolic proofs and exports unresolved premises.

Run the [Makefile](../../Makefile) from the RustLightAST checkout after
loading the workspace environment. Only load trusted Isabelle theories.
Their commands can execute ML.

```sh
make preflight path=../Isabelle2Rust/test/unit/terms/Variables_Test.thy
make verify path=../Isabelle2Rust/test/unit/terms/Variables_Test.thy
../scripts/tv-toolchain
make translations path=../branches/stage1/Isabelle2Rust/test/unit/terms/Variables_Test.thy
```

| Target | Last check | Success condition |
| --- | --- | --- |
| `translations` | Offline Cargo build of both stages | Both library builds succeed for every export |
| `preflight` | RustLight static checks | All libraries build, declarations pass and all candidate paths resolve |
| `verify` | Same checks as `preflight` | The driver returns 2 after successful static checks while proof checking is pending |

The [driver](verify.py) exits with 1 for a failed run. GNU Make reports
a failed recipe with its own exit code. The driver records R, T and S as
`not_run` and zero proof attempts. No model or saved proof is used.

## Toolchain selection

The driver reports the selected translation mode on standard error and
records tool versions and repository revisions in `tools.json`.

| Selection | Stage 1 | Stage 2 |
| --- | --- | --- |
| `translations`, `TV_FLAGS="--locked-pair"`, or an input whose resolved path lies under `../branches/stage1/Isabelle2Rust` | Workspace lock, private Isabelle heap | Workspace lock, release profile |
| Other `preflight` and `verify` invocations | Adjacent `../Isabelle2Rust` | `../branches/stage2/Isabelle2Rust/optimize`, debug profile, `--hol-values` |

The [locked pair](locked_pair.py) reproduces a historical experiment.
The workspace guard checks the commits of both tools and their adjacent
ASTs against `workspace.json` before and after translation. It rejects a
dirty or mismatched checkout. The driver prepares a private Isabelle2025
copy with the Stage 1 Code_Target interface, isolated heaps, the locked
timeouts and an invocation-local rustfmt wrapper. The lock, formatter and
wrapper digests enter the optimizer cache key. Static checks always use
the adjacent TV session, including when translations use the locked pair.

The input theory selects its adapter. Check the imported theories and
generated types for the chosen revision. For example, the historical
Stage 1 commit `cef23098` used wrapped BigInt for `Rust_Base_Setup`,
whereas the restored convention on Isabelle2Rust main uses Peano there.
Selecting a target does not change an adapter or update the workspace lock.

## Inputs and outputs

Use Isabelle2025, Python 3.11 or later, GNU timeout and offline Cargo with
Rust 1.94.0. Supply one theory per invocation. The driver prints the run
directory before any build.

* `Export.ML` reads the original theory on the Rust heap. It takes command
  spans, resolved HOL constants and generated Cargo files from Isabelle.
  The command span index, source line and package prefix distinguish repeated
  module names. Use explicit constants and one logical Rust package per
  command. The inventory excludes checking commands. Wildcards need a separate
  named selection. External sessions beyond the Rust parent are untested.
* `tasks.json` holds the raw, unmerged obligations for each export, constant
  and stage. `stage1/imports.tsv` lists Rust setup theories. `stage1.json`
  and per-export Stage 2 receipts bind input and output digests. Source
  snapshots, commands, versions, durations and logs stay in the run.
* Each package is copied into a fresh check directory, given an offline lock
  file, and built with `cargo +1.94.0 build --offline --locked --lib`.
  `Check.thy` imports the original Rust sources and checks a closed Isabelle
  proposition combining `check_definitions` with path lookup results. The
  allowed evaluation oracle is `Code_Generator.holds_by_evaluation`.
* The candidate path uses the module override or HOL name prefix and the
  unqualified constant name. A successful lookup establishes that a function
  exists there. Renamings, visibility, exact source correspondence, call
  preparation and semantic proofs require further checks. Generic declarations
  stay polymorphic. `results.json` retains failures. The counts in
  `summary.json` are raw entry-stage counts, including repeated exports.

## Reuse

Use `TV_FLAGS="--from-run /absolute/path/to/tv-verify.XXXX"` for a prior run
of this driver. By default a local index in `cache/tv` locates receipts.
Only use trusted local run directories. Reuse checks the source and transitive
theory files, the Rust heap, collector, toolchain and output bytes. Theory
load commands such as `ML_file` disable reuse for that export. Arbitrary ML
that reads undeclared external inputs is outside this dependency model.
Old packages without receipts are regenerated. Changing the optimizer binary
or flags invalidates Stage 2. Changing the checker reruns the checks on the
same translations. Cached proof results are never read.

To isolate a trial, set `TV_FLAGS="--cache /absolute/cache --runs /absolute/runs"`.
Use `--jobs 2` to control concurrent checks and
`--opt-flag=--disable-borrow` to change optimizer settings.

## Related commands

* [Replay a corpus](../../experiments/tv/) against the current RustLight theories.
* [Exercise cache reuse and invalidation](../../tests/tv/test_cache.py) with
  `python3 -B tests/tv/test_cache.py`. This integration test uses the adjacent
  generator and debug optimizer. It keeps the run under the workspace runs
  directory or an existing directory selected with `--runs`.
