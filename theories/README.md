# Isabelle theories

[ROOT](ROOT) defines the session dependencies and the directories searched
for theory imports. Files within a session use their theory names across
directories. For example, import `RustLight_Syntax.Rust_Import` from a
dependent session.

## Follow a Rust program

| Question | Start with | Related code |
|---|---|---|
| How are names, types and expressions represented? | [RL_Syntax](syntax/RL_Syntax.thy) | [Identifiers and primitive types](base/), [syntax utilities](syntax/RL_Syntax_Util.thy) |
| How does source text enter Isabelle? | [Rust_Import](frontend/import/Rust_Import.thy) | [Lexer, parser, printer and round-trip proofs](frontend/) |
| Where are names, types and trait instances checked? | [RL_Check_Instance](elab/RL_Check_Instance.thy) | [Resolution](elab/RL_Resolve.thy), [typing](elab/RL_Typing.thy), [instances](elab/RL_Instances.thy) |
| How does a call execute? | [RL_Semantics](semantics/RL_Semantics.thy) | [Values](semantics/RL_Values.thy), [memory and ownership](semantics/memory/), [cleanup and stack proofs](semantics/proofs/) |
| How do we relate the result to a HOL function? | [Function specifications](tv/specification/TV_Fn_Spec.thy) | [Translation validation](tv/), [proof automation](tv/automation/), [coverage](tv/coverage/) |

## Build the relevant session

Run from the RustLightAST root with the [paired backend and fixtures](../docs/EXPORT.md).
For example, to check the complete module round-trip theorem, run

```sh
isabelle build -b -d ../Isabelle2Rust -d theories RustLight_Subtraction_Check
```

| Session | What it checks |
|---|---|
| `RustLight_Syntax` | Syntax, parsing, printing and crate import |
| `RustLight_Subtraction_Check` | [Module round trip](frontend/parser_correctness/modules/Roundtrip_Module.thy) and [subtraction](frontend/parser_correctness/subtraction/) |
| `RustLight_Export_Common`, `RustLight_Frontend_Split`, `RustLight_Frontend_Export` | Shared [export setup](frontend/export/) and split or merged Rust output |
| `RustLight_Semantics` | Elaboration, evaluation and [semantic properties](semantics/proofs/) |
| `RustLight_TV` | Core specifications, representations and rules |
| `RustLight_TV_Rel`, `RustLight_TV_Direct` | Relational judgments and [direct proofs](tv/direct/) |
| `RustLight_TV_Automation`, `RustLight_TV_Coverage` | [Proof automation](tv/automation/) and [coverage rules](tv/coverage/) |
| `RustLight_TV_Numeric`, `RustLight_TV_RWP` | [Numeric operations](tv/numeric/) and [relational weakest preconditions](tv/rwp/) |
| `RustLight_TV_Library` | [Reusable rules for refinement, coverage and resource effects](tv/library/) |
| `RustLight_TV_Engine` | [Forward composition, checked links and residual goals](tv/engine/) |

## Run the regression sessions

Core sessions contain the reusable theories. The [eight regression sessions](../tests/isabelle/)
use the same [ROOT](ROOT) and belong to the `RustLight_Tests` group. With the
paired backend and RustLightOA test fixtures available, run the following
from the repository root.

```sh
isabelle build -b -d ../Isabelle2Rust -d theories -g RustLight_Tests
isabelle build_log -v -M "TV proof checks" RustLight_TV_Tests
```

The [dependency audit](../tests/isabelle/tv/TV_Audit.thy) runs in
`RustLight_TV_Tests`. The [frontend round-trip proof](frontend/parser_correctness/modules/Roundtrip_Module.thy)
and Rust exports have separate sessions as listed above.

When moving a theory within a session, update the session's `directories` in
ROOT. A relative `rust_import`, `ML_file` or `external_file` resolves from
the directory of the theory that loads it. Check the qualified imports in
[experiment drivers](../experiments/) when changing a session boundary.
