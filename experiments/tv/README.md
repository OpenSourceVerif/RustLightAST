# TV translation preflight

Run these commands from the RustLightAST checkout on ZJULab after sourcing the
workspace environment. Use trusted Isabelle theories. Loading a theory executes
its commands and ML.

```sh
make preflight path=../Isabelle2Rust/test/unit/terms/Variables_Test.thy
make verify path=../Isabelle2Rust/test/unit/terms/Variables_Test.thy
python3 -B experiments/tv/test_cache.py
```

Both targets currently stop after the RustLight static checks. A successful
`preflight` requires every Rust package to build and every candidate function
path to be present. **The `verify` target exits with an error while the proof
phase is pending.** The driver marks R, T and S as `not_run` and records zero
proof attempts. No LLM or saved proof is involved.

## Pinned translation experiments

Use the two independent refactoring checkouts from the workspace lock.

```sh
../scripts/tv-toolchain
make translations path=../branches/stage1/Isabelle2Rust/test/unit/terms/Variables_Test.thy
```

`translations` builds the two Rust libraries and stops before RustLight checks.
The input selects its own adapter. Read the imported theories and inspect the
generated types. For example, Rust_Base_Setup in the pinned Stage 1 uses
wrapped BigInt for naturals. The previous release used a structural type.

The driver checks both checkouts and adjacent ASTs against `workspace.json`
before and after the run. It installs the Stage 1 read-only Code_Target hook
in a private Isabelle2025 copy and builds isolated heaps under the cache.
The optimizer uses the Stage 2 release build, the locked timeout and an
invocation-local rustfmt wrapper. The lock, wrapper and tool digests enter
the cache key. See `tools.json` and each package's command receipts.

For preflight and verification, a theory under branches/stage1/Isabelle2Rust
selects this pair automatically. To use the pinned generator on another
theory, set `TV_FLAGS="--locked-pair"`. Static checks keep the original TV heap.

## Inputs and outputs

The original adjacent-checkout mode uses Isabelle2025, Python 3.11 or later, GNU timeout, offline Cargo
with Rust 1.94.0, the adjacent Isabelle2Rust generator, and the optimizer under
`branches/stage2/Isabelle2Rust` with its adjacent AST. The optimizer runs with
`--hol-values`. The input's imported setup selects the adapter. Run one theory
per invocation. The output directory is printed before any build.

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

## Recheck built translations

Use `batch.py` from the server workspace to check existing packages against the
current RustLight theories. Supply a trusted JSON Lines inventory. For example,

```sh
python3 -B RustLightAST/experiments/tv/batch.py \
    runs/tv-p1.FeCYQdsN/primary/corpus.jsonl \
    --adapter peano --stage 1 --stage 2 --constant Variables_Test.param_id
```

Each record identifies a source inventory (`source`, `source_sha256`, `entries`)
and a compiled crate (`package`, `sha256`, `lock_sha256`). Paths are relative to
the inventory. The driver verifies the files and reuses identical checks within
the selection. It does not generate, optimize, or rebuild Rust code. Repeat
`--constant`, `--theory`, `--dataset`, `--adapter`, or `--stage` to specify
alternatives. Different filters are combined by intersection. With no filters
all built records are selected, including additional original adapters and
supplementary formatting trials. For the three main configurations use
`--adapter peano --adapter bigint --adapter u128 --stage 1 --stage 2`.

Each invocation writes to a fresh `tv-probe.*` directory below `--runs`.
`selection.json` associates source entries with keys in `probes.json`.
The `found` field counts path hits even when definitions fail. Check all three
fields for static readiness. Exit status is nonzero for an empty selection,
a changed file, a failed process, a rejected package or a missing path.
An entry hit alone establishes neither its HOL correspondence nor a proof.
