# Executing the TV rules

[The engine](../../../tools/tv/engine/) applies the following rules to the
[generated judgments](../../../tools/tv/goals/). The three top-level obligations
retain their original call scope, representation and effect clauses.

| Theory | Purpose |
|---|---|
| [TV_Links](TV_Links.thy) | Check every name before resolving a path. A ground link includes definition checking, path equality, a successful lookup and the result of preparing the call. |
| [TV_Static](TV_Static.thy) | Compile the inspection routine and a closed computation for a batch of links. |
| [TV_Bridge](TV_Bridge.thy) | Connect an exact, by-value execution summary with the original refinement. Account for dead stack slots and the entire frame. |
| [TV_Compose](TV_Compose.thy) | Prove forward rules for expressions, ordered arguments, blocks, short-circuit evaluation, branches, calls and their cleanup. |
| [TV_Cases](TV_Cases.thy) | Propagate matching result shapes, open calls with unknown declarations, generate a well-founded induction step and refute unbounded source coverage for a leading machine natural. |
| [TV_Engine](TV_Engine.thy) | Export the public rules, including shared input coverage and projection from a checked batch of declarations. |

## Proof boundary

`tv_step` relates a concrete initial memory and a HOL result to an exact
runtime value and final memory. Its continuation consumes both. For short
circuiting, the second operand's proof is a sufficient premise and its
effect is used only on the branch that evaluates it. A summary is universal
in the source input and the initial memory. It must establish the actual
number of retired slots. A wrong prediction leaves the proof open.

The solver proves execution symbolically under a single hypothesis for the
current package's `tv_links`. It audits the symbolic theorem, including its
dependencies, with no oracles allowed. The only permitted use of
`Code_Generator.holds` is the closed computation of that link hypothesis.
The engine then discharges the hypothesis. Coverage proofs and refutations
must be oracle-free. See the [regression session](../../../tests/isabelle/engine/TV_Engine_Test.thy).

The generic and method branches keep the original scoped formulas.
An induction premise permits recursive use only for strictly smaller inputs.
A remaining sufficient premise may be stronger than necessary. Its failure
does not refute the entry. A refutation requires a proof of the negated
original judgment.
