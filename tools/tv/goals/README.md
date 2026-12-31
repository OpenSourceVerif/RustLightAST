# Translation validation obligations

This driver reads paired P1 builds and P3 handoffs. It reconstructs the
source theory, Rust library environment, entry and original interface.
It emits closed R, T and S propositions or a quantified type-family task
whose component propositions share a single interpretation. All proof
statuses stay at `not_run`. No proof search is performed.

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

Qualified Rust names are split into path components before lookup. The
last component identifies a method or wrapper constructor. Rebuild older
archives with this generator before running the [proof engine](../engine/).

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
3. `plan.py` reconstructs data and callable layouts. It checks the
   exported class dependencies against each stage's parameter and
   `where` bounds. Trait methods use their real trait path and `Self`.
   `goals.ML` reimports the library with the executable RustLight parser,
   defines its environment, and checks the original source declaration.
   The environment definition must be recreated from the same package
   to load any goal.
4. `audit.py` recomputes descriptors and checks the generator lock,
   bindings, per-entry judgments, scope trees and exact file inventory.
   `requests.tsv` retains every main request including duplicate contexts.
   `groups.tsv` groups by stage, qualified constant, declaration type
   digest and configuration. Distinct packages remain separate proof
   inputs. Original special configurations are in `links/controls.tsv`.
   Entries without a package or a supported translation stay visible.

## Contracts

Both profiles use [`return_spec`](../../../theories/tv/specification/TV_Interface.thy).
Write `q = (vs, s)` for the arguments and initial memory, and `r = (v, t)` for
the return value and final memory. For each related pair `I(x,q)` in the
fixed source and target domains, `execution_refinement` requires a normal
execution to an `r` satisfying both `O(f(x),r)` and `E(q,r)`. Only the effect
relation compares the two Rust states. The adapters `fn_return_iff` and
`p4_return_iff` keep the original entry judgments and proof archives usable
under the matching generator lock. Regenerate the archive after a lock change.

[First-order goals](P4_Contract.thy) keep the full HOL domain. Nullary
entries take unit. Multiple arguments form a right-nested product. The
target scope is independent of the HOL argument and execution. The
source-indexed description uses the same layouts with the original
constructors. A code abstraction uses its registered projection, leaving
noncanonical public Rust payloads in the target scope. The wrapped natural
uses the public nonnegative invariant. Bounds on machine values leave the
source domain unchanged.

The `ground` profile uses `fn_refinement` on the real entry. The `dynamic`,
`generic` and `method` profiles use [the extended boundary](P4_Boundary.thy)
and `p4_refine` with a typed entry or method call. Both require a stable
normal return, the specified result and observable resource effects.
T and S use `target_covered` and `source_covered` on the same interface.
A held or unsupported request cannot be claimed as a verified translation.

The extended boundary includes the following checks.

* The number of actual parameters determines how many HOL arguments the
  entry consumes. Remaining arrows are represented by callable results.
  A higher-order relation applies the actual receiver in each compatible
  future placement, with a postcondition on that very execution. The
  independent runtime predicate checks the callable's shape. It does
  not require that its execution succeed. A diverging or ill-behaved
  callback can therefore leave T unprovable.
* Structural data use least fixed points. A positive recursive observation
  through a callback result uses a greatest fixed point. The generator
  rejects recursive references to an enclosing interpretation in callback
  inputs. Monotonicity and unfolding proofs remain separate obligations.
  An erased input with no singleton constructor ranges over every source
  candidate. The generator rejects an opaque result where that would
  forget an observable value.
* Effects preserve old stack slots, shared observations, the retained
  receiver and external heap resources. Extended effects compare the
  heaps after releasing the result and, separately, the transferred
  inputs. Extra cells must then be dead. Counted aliases are allowed.
  Additional stack slots must be dead on return. Exact allocation counts
  are unspecified.
* The closed-world vocabulary, trait solver, call preparation and
  execution use the pinned RustLight library semantics. Lifetimes rely
  on the trusted frontend. External implementations, general mutable
  loans, and arbitrary Rust programs outside that vocabulary are out
  of scope.

## Reading a task

Start with the entry in `requests.tsv`. Find its ordinal in the stage's
`scope.jsonl` file and verify its digest. The tree and the original
signature form a single task. Each tag points to a typed proposition in
`STAGE.ORDINAL.TAG.yxml.gz`. `ground` and `dynamic` have three closed
propositions. Generic functions and methods have the following components.

| Tag | Role |
|---|---|
| A | Target admission using the public declaration, independently of call preparation or the source model |
| P | Readiness of the actual entry or selected method at these type arguments |
| D, N | Every A implies P, and there is at least one admitted instance |
| L | HOL class obligations on the original source types, including additional layout and dispatch requirements |
| M | A nonempty, single-valued representation stable under retained storage, with the required methods' readiness and refinement contracts |
| R, T, S | Execution refinement, target coverage and source coverage for the same model |
| J | One existential choice of representations enclosing M, R, T and S together |
| X | A choice of target types satisfying A and P and the joint obligation J |

The type-level quantifiers in [the scope tree](bundle.py) bind HOL types
outside the HOL term language. A family is consequently a structured
proof task. An open R, T or S term alone does not express that task.
The target branch universally quantifies admitted Rust substitutions and
requires source types with L and J for each substitution. Model choice
precedes all calls. The converse branch requires L and X for **each**
original source type assignment. Both branches, N and D are mandatory.
An isolated concrete instance cannot discharge a family.

The source variable order follows the serializer and is checked at the
layout leaves. [The binder construction](family.ML) recovers declared
constraints and registered instance arities in the source theory. Each
type entry retains its original sort and its model sort. L has the original
sort. A stronger sort needed by a projection, constructor or class operation
must be justified on the same type before the downstream terms can be
used. This gate can fail. Type instantiation and class proofs are outside
the generation audit.

The `term_raw` codec is Isabelle's `Term_XML.Encode.term_raw`. The
`term_dag_v1` codec uses [TV_Archive.decode](archive.ML) on the parsed
YXML body. Postorder nodes share subterms. Edges are restricted to
earlier indices and leaf bound variables remain de Bruijn indices.
Every proposition is reread, certified by `Thm.cterm_of` in its theory
context and compared modulo bound variable names. The joint formulas
are built again from the decoded components. This is a check of goal
formation. Discharging the obligations, validating dependency trust and
auditing external assumptions remain proof work.

## Tests

From the repository root, use the source home built above.

```sh
python3 -B tests/tv/test_goals.py
isabelle process -l RustLight_TV -d ../Isabelle2Rust -d theories \
  -o quick_and_dirty=false -T tests/tv/P4_Test
```
