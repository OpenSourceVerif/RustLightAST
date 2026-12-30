# Replaying the closed-call validation

Work in the ZJULab workspace and load the workspace environment. Keep the matching
RustLightAST and Isabelle2Rust repositories adjacent. The run uses Isabelle2025,
the repository's Rust toolchain and Cargo's offline cache. It assumes Bash,
Python 3.10+, tar and the normal session dependencies.

Verify the published input archive against its SHA256SUMS first. To replay from
the workspace root, choose a fresh output directory.

```bash
source ./env.sh
export no_proxy=localhost,127.0.0.1,::1
RustLightAST/experiments/semantic_validation/followup/replay.sh \
  runs/tv-followup-0YcyzKZ6/evidence/inputs.tar.gz \
  "runs/closed-validation-$(date +%Y%m%d-%H%M%S)"
```

The archive contains only frozen test inputs and reference tables. The replay
builds RustLight_TV_Tests, checks the independent recursion fragment, reruns Inspect
on both sets of companion crates, checks the exact function items with rustc,
exports validate_closed, builds its runtime, executes all batches and checks
the join. The original diagnostic table and the stack-only measurement are
fixed historical controls. Only results with matching keys and complete
observations count. A dirty panic fails the comparison.

The original negative control f1 has no return branch. Its unbounded runs
must exhaust model fuel and encounter a host limit. The separate bounded
version must return n + k. The HOL proof covers the displayed tail recursion
relation. It assumes no termination axiom from the source. No general compiler
equivalence or correctness for every Rust trait implementation follows.

The primary rerun retains the hand-written Rust fixtures for comparison.
The final table substitutes the 742 measurements made with Isabelle-exported
instances after checking wrapper bodies and all three results. Stock and
regenerated frontends are checked separately. Normalizing whitespace in a
definition is an identity check on the fixture.
The execution frontier for closure-valued and productive results is finite.

The supplementary groups use the same evaluator. For values longer than
the scalar observer's capacity the archive carries native bit strings and
segmented observers. They compare each block and the final length. The
original overflowing probes remain as diagnostics. In the final table the
segmented probes must return true, and bounded language probes must complete.

To recheck an existing evidence directory, run `python3 verify.py` inside it.
The verifier consumes TSV files and needs no Isabelle installation. To
recompute the earlier raw aggregation, run `(cd rerun && python3 ../report.py)`.
Native allocation measurements are scoped to one invocation after warm-up and
include dropping the panic payload. They do not check drop order, abort or
an entire program's heap equivalence.
