# Three-way validation of generated Rust

This experiment compares the bounded RustLight interpreter with the execution
of each Stage 1 and Stage 2 Rust program. It uses the existing RustLight AST,
parser, instance checker, memory model and evaluator. It does not compare a
HOL function with its translation.

## Reproduce on ZJULab

Use the workspace environment, Isabelle2025, Python 3.12, rustc 1.94.0 and a
populated offline Cargo cache. Inputs are trusted project theories and Rust
programs. A run builds and executes those inputs. The output directory must
be new. The user heap and Cargo build directories are private to the run.

```bash
cd /data/ljy/Isabelle2Rust-workspace
source ./env.sh
export no_proxy=localhost,127.0.0.1,::1
run=$(mktemp -d "$PWD/runs/validation-XXXXXXXX")
bash RustLightAST/experiments/semantic_validation/three_way/run.sh \
    "$run/out" "$PWD/branches/stage2/Isabelle2Rust"
```

The corpus is pinned to the Stage 1 compiler at e3b1c329, the Stage 2
optimizer at affe3b61 and its sibling frontend at 77e3b108. The separate
borrowed-API suite rebuilds the same optimizer against the current RustLight
frontend (240ced0 for this experiment). The older frontend leaves fragments
of these functions unchanged. The Stage 2 borrowed entry points exist only
in the regenerated variant for these tests. Each borrowed entry is paired
with its Stage 1 value-taking function on the same values.

## Inputs and coverage

* `sweep.py` and `getpairs.py` rebuild the project exports, run the release
  optimizer, compile both libraries to metadata and hash all source paths
  and bytes. The 161 pairs from Rust_Base_Setup and one isolated diagnostic
  export are recorded separately in the report. The diagnostic loads the
  production backend locally in an Isabelle theory importing Main.
* `parse.py` uses an absent symbol as a sentinel after successful parsing and
  declaration checking. Sentinel rows are excluded from call counts.
  `Screen.thy` separately instantiates every top-level function in the table
  with bool for each type parameter. A failed bound here only rules out that
  substitution. This is an ML-only probe.
* `broad.py` collects public signatures in the first declared module. It
  synthesizes small inputs, including shallow recursive data and callbacks.
  Rust compilation checks the proposed observer against each stage.
  `broad/skipped.tsv` records rejected or unsupported candidates. Each
  row is a candidate, so a rejected seed can share a function with a
  successful call. The other suites can also exercise a skipped function.
* `matrix.py` and `targeted.py` add bounded data, generic methods, lists,
  sorting, trees, higher-order functions and typed witnesses. The
  `bool_impl` group supplies test instances. Only generated definitions are
  under test. The test implementations carry no proof of class laws.
* `interfaces.py` reuses the generated-semantics regression tests, including
  the abort protocol and closure captures. `refresh.sh` builds the isolated
  optimizer for direct tests of borrowed APIs. No source in the original
  project is edited.
* `replay.py` keeps the strict result on the full sources. It retries the
  four pairs containing a hand-written, wholly test-gated module with a
  zero-byte file at the same path. It checks the entire file digest against
  the reviewed list. Any new or changed test file requires another review.
  Rust runs both forms. The report checks identical native observations.
  A test-enabled build is outside this comparison.

## Execution and comparison

1. Isabelle/ML uses `@{code validate_closed}` in the generated copy of Compare.thy.
   The original `validate_batch` remains available for pre-unwind diagnostics.
2. `gen/Export_Validation.thy` exports that same definition through
   Isabelle2Rust. Code equations prove the byte rewrites. The driver
   transports file paths, bytes, names, fuel and output rows. All evaluation
   rules come from the exported theory.
3. `native45.py` runs the program itself, compiled by rustc with edition
   2024, overflow checks and unwinding. Only the native driver uses
   `catch_unwind`. Each invocation runs in a separate process with a
   four-second host limit and core dumps disabled.

All three evaluate the same nullary Rust wrappers on copies of each package.
The native driver is appended only for native execution. Keys are the package
and wrapper name. Splitting a large batch changes only the requested names.
The two interpreter outputs must agree on the tag, payload and cleanup flag.
The native comparison checks the typed scalar or panic. Both outcomes require all interpreter slots and cells to be dead after
leaving the closed observer. Only panic triggers the unwind boundary. A dirty
panic is a failure, even when both evaluators agree. The optional follow-up
measures live allocation deltas on the native side. Neither check compares
panic text or destructor order. See [follow-up](../followup/README.md).

Start with budget 512. Retry news and tuple_values at 2048, then tuple_values
at 8192. A regular call uses one additional call-boundary layer. Reports keep
the original observations and count a retry once. A model timeout, native
timeout or native stack overflow cannot establish divergence. Four selected
calls to Recursion_Test.f1 have no finite three-way observation. They are
listed in `unresolved.tsv` separately from agreements.

The report keeps the observed expression for every test. A tag comparison
can distinguish variants but can miss a different payload. Some observers
project one tuple field or apply a returned function to selected arguments.
Short bool lists use a leading-one encoding. Counts are test observations,
not distinct functions, inputs or theorems.

## Trusted components

The two interpreter routes share one HOL definition. They share frontend
logic and may share mistakes. Isabelle2Rust exports the Rust evaluator and
also generates the tested programs. The direct native route avoids running
the model. All routes still depend on the wrappers and the observation
choice. rustc is trusted for type and borrow checking, compilation and runtime
behavior in the recorded configuration. This experiment does not formalize
rustc, prove borrow safety or cover arbitrary external trait implementations.

Rust export uses the existing byte, identifier, integer and list adapters.
The default `LISTS=blocks` adds persistent blocks for length, indexing, slicing, update
and append in the temporary export setup. These are generic runtime primitives,
not HOL proofs. They cannot inspect RustLight types or events. The adapter tests
exercise sharing, block boundaries, out-of-range updates and exhausted byte
views. Use `LISTS=plain` to retain the original linked lists, which can be slow
on large memories. No generated Rust source is patched.

## Audit

`proof-audit.txt` records the symbolic and evaluation-backed facts in TV_Audit.
`observations.tsv` is the final per-call table. `summary.json` separates
the raw input pass, test-configuration retries, depth retries, paired
comparison, and per-stage totals. Missing or duplicated keys and differing
test inputs invalidate the run. A discrepancy produces a nonzero exit.
`coverage.tsv` lists the packages reached with or without a test instance.
Use the per-suite TSVs to audit each runner independently. Host resource limits
are distinct from the modeled timeout tag.

## Bounded value checks

The structure suite adds 914 observations, paired across the two stages.
It records more than just the outer discriminant.

* For trees, enumerate every two-bit leaf and every one-branch tree with
  all four labels at each position. Include two asymmetric deeper trees.
  Compare mirror, flip and their generated transformation chain by a
  preorder base-8 encoding with a branch bit and both payload bits.
* For lists, enumerate all bit-pair lists up to length two. Observe every
  element after swap and reverse. For partition, preserve both output
  lists using two base-32 digits, each with a leading one.
* For nested expressions, use every three-bit leaf and selected Not,
  And and If contexts. Record the constructor, condition and payload of
  every node with a base-16 prefix encoding.
* For higher-order functions, exercise all four unary Boolean truth tables
  as move closures and both input values. Test both branch choices and
  every ordered function pair in choose_fun and compose.

The encodings distinguish values in the stated finite bounds. They are
test observers, not general encoders for arbitrary data. The interpreter
subprocess limit is 7200 seconds per shard by default; the native limit
is per individual call. Machine load can affect resource-limit outcomes.

`test_observers.py` checks the chosen finite payloads and Boolean truth
tables against independently computed vectors. These controls run after
the actual calls and cannot supply a missing observation. `test_report.py`
injects wrong values, wrong types, failed cleanup and malformed result sets
to check that the comparator distinguishes them.
