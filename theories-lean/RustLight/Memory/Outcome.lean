import RustLight.Memory.Values

/-!
# Outcomes

How an evaluation ends: the first part of `theories/semantics/memory/RL_Events.thy`. A panic
has a reason, and so has a program that is stuck; Isabelle has neither.
-/

namespace RustLight

/-- Why a program panics. The debug build of Rust is meant, which checks every
arithmetic overflow. -/
inductive PanicReason
  | ExplicitPanic
  | Message (text : Bytes)
  | AddOverflow | SubtractOverflow | MultiplyOverflow | NegateOverflow
  | DivideByZero | DivideOverflow
  | RemainderByZero | RemainderOverflow
  | ShiftLeftOverflow | ShiftRightOverflow
  | IndexOutOfBounds (index length : Nat)
  | RangeStart (index length : Nat)
  | RangeEnd (index length : Nat)
  | RangeOrder (start stop : Nat)
  | SplitOutOfBounds
  | AlreadyBorrowed | AlreadyMutBorrowed
  deriving Repr, DecidableEq

/-- Why a program is stuck. All but `Unknown` are undefined behaviour, which
only unsafe code has, or a program that rustc rejects:

* `Dangling`: the storage has ended;
* `Uninit`: there is no value, it was moved out or never written;
* `Bounds`: outside of the array;
* `NoStorage`: a pointer that is only an address, like null;
* `Alias`: against the aliasing rules (`Memory/TreeBorrows.lean`);
* `ReadOnly`: a write to a constant or an immutable `static`;
* `BadFree`: freed twice, or not a block of the heap;
* `Invalid`: a value its type does not have;
* `Align`: the address is not a multiple of the alignment of the type;
* `Contract`: a function was called although what it asks for does not hold, like
  `unreachable_unchecked`;
* `Unknown`: the semantics has no meaning for it. -/
inductive Fault
  | Unknown
  | Dangling | Uninit | Bounds | NoStorage | Alias | ReadOnly | BadFree | Invalid | Align | Contract
  deriving Repr, DecidableEq, Inhabited

/-- `RL_Events.outcome`. A jump may name the loop or the block it is for by a
label, and `break` may have a value; Isabelle has neither. -/
inductive Outcome (α : Type)
  | ResVal (a : α)
  | ResReturn (v : Val)
  | ResBreak (l : Option SymId) (v : Val)
  | ResContinue (l : Option SymId)
  | ResPanic (reason : PanicReason)
  | ResTimeout
  | ResStuck (why : Fault := .Unknown)
  deriving Repr, Inhabited

end RustLight
