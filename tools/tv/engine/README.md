# Deterministic validation of generated judgments

The driver reads a trusted [P4 archive](../goals/) and the actual Rust
packages. It uses the [common proof library](../library/) and
[forward rules](../../../theories/tv/engine/). The driver has no input
for saved answers, proof hints, per-function tactics or model calls.
Isabelle executes commands in the supplied source theories. Only use
trusted checkouts, sources and heaps.

## Run two checks

Use the same project build of Isabelle2025 as the generator. Run from the
RustLightAST repository root. Set `P4` to an absolute directory containing
`verified/` (the output of `generate.py`) and `audit/`. If the generation
directory was named `goals`, link it as `verified` in a new directory and
link its matching audit there. Set `SOURCE` to the generator's original
`source/` directory. Set `OUT` to a new absolute path outside the repository
and use a private Isabelle user home with the paired backend available.

```sh
mkdir "$OUT"
mkdir -p "$OUT/session/named"
cp -R "$SOURCE/candidates" "$OUT/session/"
{
  echo "session P6Inputs in \"$PWD/tools/tv/engine\" = RustLight_TV_Engine +"
  echo '  options [timeout = 600, quick_and_dirty = false]'
  echo '  theories TV_Inputs'
  sed 's/= RustLight_TV_Numeric +/= P6Inputs +/' "$SOURCE/ROOT"
} > "$OUT/session/ROOT"
isabelle build -b -d ../Isabelle2Rust -d theories -D "$OUT/session" -o quick_and_dirty=false -j 2
e=tools/tv/engine
python3 -B "$e/run.py" "$P4" "$OUT/session" "$OUT/first" --jobs 4
python3 -B "$e/run.py" "$P4" "$OUT/session" "$OUT/second" --jobs 4
python3 -B "$e/audit_engine.py" "$P4" "$OUT/first" "$OUT/second" "$OUT/report"
```

`--only RECORD ...` restricts a diagnostic run. The final audit requires
the complete inventory. Each pair runs in its own Isabelle process with
a 1,800 second guard. A timeout or malformed receipt fails the run.
Each stage constructs a fresh environment and contract table. The package
key covers the source tree, Cargo manifest and lock. Both stages read
the same source context. For an independent input check, regenerate a
second archive, compare the audit directories and use it for the second
run. Archives predating qualified path splitting must be regenerated.

## Read a receipt

* [run.py](run.py) validates the generator lock, scope tree, identification
  of the two stages, term digests and package identity. [driver.ML](driver.ML)
  checks the actual source type, symbol path, refinement and coverage
  interfaces. It reconstructs the sealed formulas from their constituents.
* [frontend.ML](frontend.ML) separates declaration inspection from the checked
  elaboration facts used in a proof. [compose.ML](compose.ML) selects direct
  alignment or forward synthesis. It builds exact value and memory assertions,
  uses only previously audited summaries reached by resolved calls in this
  environment, and checks the original entry with its resource obligations.
  Cyclic dependencies do not enter the contract table.
* [solver.ML](solver.ML) builds target decoders and source witnesses.
  It can prove a source-coverage failure for a leading unbounded natural
  represented by a machine integer. The original refinement remains
  independent. An unresolved recursive entry can acquire a size induction
  hypothesis with an explicit decrease premise.
* `checked.tsv` binds each original digest to a status and a checked
  conclusion. `bindings.tsv`, `contracts.tsv`, `steps.tsv`, `joint.tsv`
  and `barriers.tsv` identify lookups, summaries, intermediate goals,
  joint certificates and unsuccessful composition attempts. Optional
  files are created only when their event occurs.
* `.state` files contain the full conditional theorem or a closed conclusion.
  Read them with `TV_Archive.decode (YXML.parse_body (File.read path))`.
  `Thm.prems_of` on the conditional theorem gives its open premises.
  The state records preserve the judgment and assumptions. Replay the
  driver to reconstruct the derivation. A digest or printed conclusion
  alone cannot establish a theorem.
* [audit_engine.py](audit_engine.py) compares both executions, validates
  earlier contract dependencies and checks the joint receipts. It writes
  `manifest.sha256`, `requests.tsv`, `groups.tsv`, `summary.tsv` and
  `remaining.tsv`. Each remaining file is relative to its record directory.
  A raw `.yxml` points to an unchanged input. An invalid declaration sort
  requires repair before proof search.

`R_leaf`, `T_leaf` and `S_leaf` count separate deductions on the given
parameters. Generic and method tasks also require the sealed conditions
for admission, readiness, interpretations and both quantifier directions.
Their leaves alone never count as a validated family. `RT` and `joint`
are nested totals. Only a joint receipt with no source hold counts for all
three judgments. Repeated requests must agree before receiving credit.

## Current scope

The exact summary path supports straight-line by-value expressions, boolean
operations, conditionals, tuples, some unary and binary operations, and
direct calls whose arguments and return representations can be established.
Heap-owning recursive layouts, general closures, method selection and
arbitrary class interpretations usually leave premises. Inspect the
residuals before extending the rules. A failed attempt supplies no evidence
against correctness. Only a checked negation gets the `refuted` status.

```sh
isabelle build -b -d ../Isabelle2Rust -d theories -o quick_and_dirty=false RustLight_TV_Engine_Tests
python3 -B -m unittest discover -s tests/tv
```
