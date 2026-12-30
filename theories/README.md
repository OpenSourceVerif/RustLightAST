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

Run from the RustLightAST root with the [paired backend and fixtures](../EXPORT.md).
For example, to check the complete module round-trip theorem, run

```sh
isabelle build -b -d ../Isabelle2Rust -d theories RustLight_Subtraction_Check
```

| Session | What it checks |
|---|---|
| `RustLight_Syntax` | Syntax and [frontend examples](frontend/tests/) |
| `RustLight_Subtraction_Check` | [Module round trip](frontend/parser_correctness/modules/Roundtrip_Module.thy) and [subtraction](frontend/parser_correctness/subtraction/) |
| `RustLight_Export_Common`, `RustLight_Frontend_Split`, `RustLight_Frontend_Export` | Shared [export setup](frontend/export/) and split or merged Rust output |
| `RustLight_Semantics` | Elaboration, evaluation, [semantic properties](semantics/proofs/) and [regressions](semantics/tests/) |
| `RustLight_TV` | Core specifications, rules and [proof dependency audit](tv/tests/TV_Audit.thy) |
| `RustLight_TV_Rel`, `RustLight_TV_Direct` | Relational judgments and [direct proofs](tv/direct/) |
| `RustLight_TV_Automation`, `RustLight_TV_Coverage` | [Automated proofs](tv/automation/tests/) and coverage tests |
| `RustLight_TV_Numeric`, `RustLight_TV_RWP` | [Numeric operations](tv/numeric/) and [relational weakest preconditions](tv/rwp/) |

When moving a theory, preserve its session and update the session's
`directories` in ROOT. A relative `rust_import`, `ML_file` or `external_file`
resolves from the directory of the theory that loads it. Keep these files
together. The [experiment drivers](../experiments/) consume the built sessions.
