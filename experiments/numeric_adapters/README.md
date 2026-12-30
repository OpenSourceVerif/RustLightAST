# Numeric adapter validation

The numeric session extends RustLight with a typed payload interface for structural naturals, the Source_BigInt wrappers, and Checked128. The profile names in the P1 ledger are peano, bigint and u128. Direct BigInt, BigUint, Dashu, and the special Word setups are outside this experiment.

## Interpretation

The Peano representation uses peano_layout.rep and its actual Box chains. The representation lemmas give unique decoded payloads and footprints, arbitrary finite inputs, and fresh exact clones. Check_Bodies constructs disjoint inputs and supplies caller slots for shared parameters. It uses check_definitions and eval_call on the original crate, checks the borrowed slots and decoded values and demands dead local slots and a clean heap after dropping the result and caller inputs. The test uses 2048 steps of evaluator fuel.

The Wrapped interface assumes the locked num-bigint implementation has mathematical signed arithmetic, ordering, sign and byte conversions, infinite two's-complement bit operations and ordinary Clone behaviour. It assumes correctly expanded wrapper macros, standard library binding, and successful allocation within implementation capacity. Nat has nonnegative payloads. Public conversion of a negative integer clamps to zero. An invalid internal Nat payload is rejected. Integer and Int are distinct kinds. The Checked interface assumes Rust's checked operations, casts, Option handling and panicking expect/unwrap. It retains intermediate overflow, MIN divided by negative one, and the runtime's explicit zero-divisor cases. Stuck, timeout and panic are distinct. An invalid input or rejected literal cannot be counted as a run-time panic.

TV_Numeric_Expr executes a restricted, value-level fragment on the original parsed bodies. Its supported arguments are owned natural numbers and shared natural references. It handles arithmetic, comparisons, short circuiting, checked calls, literal constructors, imported and recursive calls, and branch expressions. It requires the canonical bindings and a well-typed input. It checks for shadowing, arity, supported signatures, argument domains, and scalar return shape. It does not establish typing or linear use, expand macros, or express BigInt heap effects. A call limit of 128 and an expression depth of 64 are test parameters. These observations cannot discharge the full RustLight evaluator or any refinement, coverage or resource obligation.

The main differential grid exercises native runtime calls, checked standard primitives and four generated functions from ArithmeticPeano_Test. Compare_Numeric implements the test compositions in Isabelle. Check_Bodies independently reads those four real functions from both translation stages. The body rows are a subset of the grid. The Rust driver is added as a binary in an isolated copy and the library files are hash checked before and after execution. No extra dependency is introduced. Rust panics other than expected Option and range failures abort the driver.

## Replay

Use a fresh directory on ZJULab. Arrange RustLightAST, its adjacent Isabelle2Rust backend and RustLightOA fixtures as in the workspace instructions. Set USER_HOME to a dedicated Isabelle home and use the locked Isabelle2025 and Rust 1.94.0 environment. From RustLightAST with P1, P2 and OUT pointing to absolute paths of the frozen inputs, the assertion round and the fresh output directory, run

    isabelle build -b -o quick_and_dirty=false -d ../Isabelle2Rust -d theories RustLight_TV_Numeric
    python3 -Bu experiments/numeric_adapters/native.py "$P1" "$OUT/native"
    bash experiments/numeric_adapters/probe.sh "$OUT/native" "$OUT/comparison"
    python3 -Bu experiments/numeric_adapters/corpus.py "$P1" "$P2" "$OUT/corpus" 16

The corpus audit uses every compiled main-profile package and its lock, with the existing strict and library views reported separately. Only the library view can disable an entire file guarded by cfg(test). It preserves the original file and module paths. Duplicate entries are retained in the audit and compared once by content and lock. The ledger snapshot, pinned dependencies and expected row counts are deliberate regression checks. The scripts require Python assertions to be enabled.
