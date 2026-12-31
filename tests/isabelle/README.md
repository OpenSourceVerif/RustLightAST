# Isabelle regressions

[Session definitions](../../theories/ROOT) keep the production theories
independent of test fixtures. To run all eight test sessions, follow the
[build instructions](../../theories/README.md#run-the-regression-sessions).
To run just one, replace `-g RustLight_Tests` with its session name.

| Session | Checks | Entry theories |
|---|---|---|
| `RustLight_Syntax_Tests` | Syntax examples, parser and printer behavior, crate import | [RL_Syntax_Test](syntax/RL_Syntax_Test.thy), [Frontend_Test](syntax/Frontend_Test.thy) |
| `RustLight_Semantics_Tests` | Elaboration, memory, generated functions | [RL_Elab_Test](semantics/RL_Elab_Test.thy), [RL_Memory_Test](semantics/RL_Memory_Test.thy), [RL_Generated_Test](semantics/RL_Generated_Test.thy) |
| `RustLight_TV_Tests` | Translation validation examples and proof dependency checks | [TV_Audit](tv/TV_Audit.thy) |
| `RustLight_TV_Automation_Tests` | Direct proofs, proof automation and coverage | [TV_Forward_Test](automation/TV_Forward_Test.thy), [TV_Automation_Test](automation/TV_Automation_Test.thy), [TV_Coverage_Test](automation/TV_Coverage_Test.thy) |
| `RustLight_TV_Numeric_Tests` | Numeric adapter boundaries and invalid inputs | [TV_Numeric_Test](numeric/TV_Numeric_Test.thy) |
| `RustLight_TV_RWP_Tests` | Relational verification condition generation | [TV_Rel_VCG_Test](rwp/TV_Rel_VCG_Test.thy) |
| `RustLight_TV_Engine_Tests` | Qualified paths, oracle boundaries, source and target coverage, missing callees | [TV_Engine_Test](engine/TV_Engine_Test.thy) |
| `RustLight_TV_Library_Tests` | [Registered rules](library/audit.ML), sort constraints, witnesses and negative cases | [TV_Library_Test](library/TV_Library_Test.thy) |

The [Rust fixtures](../fixtures/) are shared inputs. The elaboration tests also
read `../RustLightOA/tests/fixtures/integrated_tree` relative to the repository
root. The [wrapped-number contract](../../theories/elab/contracts/wrapped.rs)
belongs to the semantics itself and is checked when building the core.

Existing core theory names remain qualified by their original sessions.
Use the session from this table for a test theory. For example, the syntax
export experiment imports `RustLight_Syntax_Tests.RL_Syntax_Test`.
