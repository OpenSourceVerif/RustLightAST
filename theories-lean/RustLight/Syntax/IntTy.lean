/-!
# Integer types

`theories/base/RL_Types.thy`, and the ranges from `theories/semantics/memory/RL_Events.thy`.
-/

namespace RustLight

/-- `RL_Types.int_ty`. `Usize` and `Isize` are 64 bits wide, and are types of
their own: a `usize` is not a `u64`. -/
inductive IntTy
  | U8 | U16 | U32 | U64 | U128 | Usize
  | I8 | I16 | I32 | I64 | I128 | Isize
  deriving Repr, DecidableEq, Inhabited

/-! ## Ranges -/

/-- `RL_Events.int_width`. -/
def width : IntTy → Nat
  | .U8 | .I8 => 8
  | .U16 | .I16 => 16
  | .U32 | .I32 => 32
  | .U64 | .I64 | .Usize | .Isize => 64
  | .U128 | .I128 => 128

/-- `RL_Events.signed_ty`. -/
def signed_ty : IntTy → Bool
  | .I8 | .I16 | .I32 | .I64 | .I128 | .Isize => true
  | _ => false

/-- `RL_Events.low_int`. -/
def low_int (t : IntTy) : Int :=
  if signed_ty t then -(2 ^ (width t - 1)) else 0

/-- `RL_Events.high_int`. -/
def high_int (t : IntTy) : Int :=
  low_int t + 2 ^ width t - 1

def in_range (t : IntTy) (n : Int) : Bool :=
  low_int t ≤ n && n ≤ high_int t

/-- `RL_Events.cast_int`: the value of type `t` with the low bits of `n`. -/
def cast_int (t : IntTy) (n : Int) : Int :=
  if signed_ty t then n.bmod (2 ^ width t) else n % 2 ^ width t

end RustLight
