# Ground obligations for the TV corpus

This driver reads paired P1 builds and P3 handoffs. It reconstructs the
source theory, Rust entry and library environment, and checks the formation
of three separate Isabelle propositions. There is no proof search. Every
proof status stays at `not_run`.

## Inputs and replay

Use trusted theories and a new working directory. Theory commands and
generated ML run with the privileges of the invoking account. This driver
uses Python 3.12 and the project build of Isabelle2025 with
`Code_Target.get_printings`. Use a clean adjacent Isabelle2Rust checkout
at the release's generator revision. The original manifest paths, input
trees, Cargo packages and lockfiles must remain available.

* `release` contains the P1 ledger, manifests, build pairs, named and HOL
  source contexts, and P3 handoff files.
* `seed` is an Isabelle user home for the same distribution. The preparation
  script copies it into two private homes. The serializer observer lives
  only in the private export copy.
* `work` must be a new path outside the source trees. Keep all the outputs
  together. The script refuses to reuse an output directory.
* `holds.tsv` is a separate review file with columns `constant` and `reason`.
  It can flag a known dependency on a skipped proof. Omission leaves
  every source pending review. The file cannot select or rewrite a goal.

```sh
# Set release, seed, work and holds to absolute paths.
g="$PWD/tools/tv/goals"
python3 -B "$g/prepare.py" "$release" "$seed" "$work"
export USER_HOME="$work/source/home"
cd "$work"
python3 -B "$g/provenance.py" "$release" named observe --jobs 8
python3 -B "$g/hol.py" "$release" hol observe 8
python3 -B "$g/signatures.py" "$release" targets 8
python3 -B "$g/inventory.py" "$release" named hol targets links
python3 -B "$g/generate.py" "$release" links targets named hol source goals --jobs 8
python3 -B "$g/audit.py" "$release" targets named hol goals audit --holds "$holds"
```

Use `--only RECORD ...` on the generation command to debug a subset in a
fresh output directory. The audit requires the full set. To independently
reproduce a run, repeat every command in a new directory and compare all
audit tables. Compressed term paths in the tables are relative to the
goals directory. The SHA-256 fields cover the uncompressed YXML terms.

## What is checked

1. `trace.ML` observes the serializer's resolved names. Named exports
   are replayed at their original command. HOL uses the original explicit
   batch, including roots that have no function. Compare generated files
   against the release. Never infer the target from lowercasing a name.
2. `Signatures.thy` builds the RustLight environment from the same library
   view as P3. Only complete files controlled by the test configuration
   are disabled. Resolve argument types, return types and constructor
   fields, retaining generic type variables and constraints. Check the
   original manifests, stage receipts, package contents and Cargo locks.
3. `plan.py` builds a graph of closed types and traces the constructors.
   `goals.ML` imports the same library using the executable RustLight parser,
   defines the package environment and certifies the source constant in its
   original command context. Recheck every generated term after decoding its
   YXML. The environment definition is reconstructed from the matching
   package on replay. A term needs this theory context to be used.
4. `audit.py` recomputes the join and input descriptors. It checks the
   generator lock, per-entry results, file inventory and judgment markers.
   `requests.tsv` retains every main request, including duplicate contexts.
   `groups.tsv` groups by stage, qualified constant, declaration type digest
   and configuration. Different packages are kept for proof. Extra original
   settings are in `links/controls.tsv`. A missing export never becomes a
   counterexample.

## Contract and limits

[The contract](P4_Contract.thy) uses the full HOL type. Zero parameters
give unit. Multiple parameters form a right-nested product. A separate
target-only description accepts legal values and resources without reference
to the HOL argument or successful execution. The source-indexed description
checks the same layout with the original constructors. A code abstraction
uses its registered projection, leaving noncanonical Rust payloads in the
target domain. Recursive shapes use least fixed points. Machine integers
retain their bounds. The wrapped natural uses the nonnegative public
constructor invariant of the pinned library.

R uses `fn_refinement` for the actual source function and entry path.
T uses `target_covered` and S uses `source_covered` for the same call scope
and interface. The effects require preservation of shared data and the
old stack, cleanup of new stack slots and all unreturned owned allocations,
and preservation of the old heap outside transferred ownership. This
profile supports owned data and top-level shared inputs. It does not
promise exact allocation counts.

Missing generic family and dispatch contracts, closures, unsupported
layouts and trait methods without independent functions remain explicit.
No concrete type is substituted for an arbitrary parameter. Contract
formation does not establish nonemptiness, external library assumptions,
coverage, dependency trust, or execution correctness. Proof work must
check those separately before reporting any TV results.

## Tests

From the repository root, use the source home built above.

```sh
python3 -B tests/tv/test_goals.py
isabelle process -l RustLight_TV -d ../Isabelle2Rust -d theories \
  -o quick_and_dirty=false -T tests/tv/P4_Test
```
