# Numeric adapter validation

The numeric session extends RustLight with a typed payload interface for structural naturals, the Source_BigInt wrappers, and Checked128. The profile names in the P1 ledger are peano, bigint and u128. Direct BigInt, BigUint, Dashu, and the special Word setups are outside this experiment.

## Interpretation

The Peano representation uses peano_layout.rep and its actual Box chains. The representation lemmas give unique decoded payloads and footprints, arbitrary finite inputs, and fresh exact clones. Check_Bodies constructs disjoint inputs and supplies caller slots for shared parameters. It uses check_definitions and eval_call on the original crate, checks the borrowed slots and decoded values and demands dead local slots and a clean heap after dropping the result and caller inputs. The test uses 2048 steps of evaluator fuel.

The Wrapped interface assumes the locked num-bigint implementation has mathematical signed arithmetic, ordering, sign and byte conversions, infinite two's-complement bit operations and ordinary Clone behaviour. It assumes correctly expanded wrapper macros, standard library binding, and successful allocation within implementation capacity. Nat has nonnegative payloads. Public conversion of a negative integer clamps to zero. An invalid internal Nat payload is rejected. Integer and Int are distinct kinds. The Checked interface assumes Rust's checked operations, casts, Option handling and panicking expect/unwrap. It retains intermediate overflow, MIN divided by negative one, and the runtime's explicit zero-divisor cases. Stuck, timeout and panic are distinct. An invalid input or rejected literal cannot be counted as a run-time panic.

TV_Numeric_Expr executes a restricted, value-level fragment on the original parsed bodies. Its supported arguments are owned natural numbers and shared natural references. It handles arithmetic, comparisons, short circuiting, checked calls, literal constructors, imported and recursive calls, and branch expressions. It requires the canonical bindings and a well-typed input. It checks for shadowing, arity, supported signatures, argument domains, and scalar return shape. It does not establish typing or linear use, expand macros, or express BigInt heap effects. A call limit of 128 and an expression depth of 64 are test parameters. These observations cannot discharge the full RustLight evaluator or any refinement, coverage or resource obligation.

The main differential grid exercises native runtime calls, checked standard primitives and four generated functions from ArithmeticPeano_Test. Compare_Numeric implements the test compositions in Isabelle. Check_Bodies independently reads those four real functions from both translation stages. The body rows are a subset of the grid. The Rust driver is added as a binary in an isolated copy and the library files are hash checked before and after execution. No extra dependency is introduced. Rust panics other than expected Option and range failures abort the driver.

## Ordinary RustLight calls

The general evaluator now handles all three profiles. The comparison with TV_Numeric_Expr remains available as a separate regression. General_Calls loads Rust source with the library configuration and requires check_definitions, prepare_instance and eval_call. It builds the actual value or shared argument according to each signature. It checks surviving caller slots and the contents of shared arguments, drops returned values, runs caller cleanup and requires a dead stack and heap. A panic unwinds local slots to the call boundary. The evaluation limit is 2048. Any missing entry, failed preparation, stuck result, timeout, surviving owner or changed input fails the grid comparison.

The checked operations use a private method target set by the instance checker. The resolver discards incoming targets. Fallible arithmetic and conversion report the appropriate checked, Option, unwrap, expect and fallback behaviour. The standard Option constructors used in division patterns have an internal path outside the source table. String::from on a literal supports generated panic messages. Reverse iteration over byte slices runs the real closure on each borrowed byte and retains the caller's storage. Check_Literal compares both byte string and borrowed array calls to the Stage 2 helper on an empty slice, individual bytes, a name, mixed high bits and all 256 byte values.

Wrapped numbers have an opaque, non-Copy BigInt payload. The runtime wrappers are ordinary tuple structs, with a nested Integer inside Int. Arithmetic consumes values and comparisons read places. Clones carry independent payloads. The model does not count digit buffers, allocator internals, panic text or process stack limits. Allocation success and the external crate implementation are assumptions. The library contract in theories/elab/contracts/wrapped.rs fixes the import, layout, two implementation items, macro definitions and invocations by parsed declaration equality. The implementation bodies and all ordinary functions are checked. The operator semantics assumes the effects of that exact expansion, without a general Rust macro expander. The corpus audit pins num-bigint 0.4.6, num-integer 0.1.46 and num-traits 0.2.19. Synthetic probes exercise the expressions evaluated inside the native driver, including signed big-endian literals. Generated functions and runtime functions are called directly. No source function is replaced.

The optional boundary suite also runs the unchanged mixed_subtraction entry. On the frozen main version de7f8af7, its Peano version exhausts the process stack. The suite checks the native SIGABRT and diagnostic separately from three bounded RustLight timeouts. It expects a normal return on both other profiles. It also checks two large wrapped results and the HOL abort in yot_literal. A later generator change should update this versioned regression only after recording new evidence. No conclusion about divergence or refinement follows from finite tests.

## Replay

Use a fresh directory on ZJULab. Arrange RustLightAST, its adjacent Isabelle2Rust backend and RustLightOA fixtures as in the workspace instructions. Set USER_HOME to a dedicated Isabelle home and use the locked Isabelle2025 and Rust 1.94.0 environment. From RustLightAST with P1, P2 and OUT pointing to absolute paths of the frozen inputs, the assertion round and the fresh output directory, run

    isabelle build -b -o threads=4 -o parallel_proofs=0 -o quick_and_dirty=false -d ../Isabelle2Rust -d theories RustLight_TV_Numeric
    python3 -Bu experiments/numeric_adapters/native.py "$P1" "$OUT/native"
    bash experiments/numeric_adapters/probe.sh "$OUT/native" "$OUT/comparison"
    here="$PWD/experiments/numeric_adapters"
    python3 -Bu "$here/corpus.py" "$P1" "$P2" "$OUT/corpus" 16
    python3 -Bu "$here/general.py" "$OUT/native" "$OUT/calls"
    python3 -Bu "$here/handoff.py" "$P1" "$OUT/corpus/audit.tsv" "$OUT/names"
    (cd "$here" && isabelle process -d ../../../Isabelle2Rust -d ../../theories -l RustLight_Semantics -o quick_and_dirty=false -T Check_Bindings)
    awk -F '\t' '$3 == "holBasef01" {print $3 "\t" $2 "\t" $5}' "$OUT/corpus/audit.tsv" > "$OUT/hol.tsv"
    bash "$here/literal.sh" "$(awk '$2==2 {print $3}' "$OUT/hol.tsv")" "$OUT/literal"
    python3 -Bu "$here/boundaries.py" "$OUT/corpus/audit.tsv" "$OUT/hol.tsv" "$OUT/edges"

Use an absolute OUT path, offline Cargo with the pinned toolchain and a 64 MiB stack limit on the Linux host. Check_Bindings requires every negative test to parse and then fail definition checking. The handoff lists exact P1 name hits in the library function table. It never guesses a target for a missing name or instantiates a generic function.

The corpus audit uses every compiled main-profile package and its lock, with the existing strict and library views reported separately. Only the library view can disable an entire file guarded by cfg(test). It preserves the original file and module paths. Duplicate entries are retained in the audit and compared once by content and lock. The ledger snapshot, pinned dependencies and expected row counts are deliberate regression checks. The scripts require Python assertions to be enabled.
