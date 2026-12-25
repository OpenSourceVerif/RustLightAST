/-!
# Integer types
-/

namespace RustLight

/-- `RL_Types.int_ty`. `Usize` and `Isize` are 64 bits wide, and are types of
their own: a `usize` is not a `u64`. -/
inductive IntTy
  | U8 | U16 | U32 | U64 | U128 | Usize
  | I8 | I16 | I32 | I64 | I128 | Isize
  deriving Repr, DecidableEq, Inhabited

end RustLight
