import RustLight.Semantics.Values

/-!
# Outcomes and operators

`theories/semantics/RL_Events.thy`. A panic has a reason, and so has a program
that is stuck; Isabelle has neither.
-/

namespace RustLight

/-! ## Outcomes -/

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
* `Alias`: against the aliasing rules (`Borrows.lean`);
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

/-! ## Integers -/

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

/-- `RL_Events.checked_int`, with the reason of the panic. -/
def checked_int (t : IntTy) (n : Int) (overflow : PanicReason) : Outcome Val :=
  if in_range t n then .ResVal (.VInt t n) else .ResPanic overflow

/-- A bitwise operator, on the two's complement representation. -/
def bitwise (t : IntTy) (f : BitVec (width t) → BitVec (width t) → BitVec (width t)) (a b : Int) : Val :=
  let r := f (.ofInt _ a) (.ofInt _ b)
  .VInt t (if signed_ty t then r.toInt else r.toNat)

/-- `RL_Events.int_binop`: `a op b` for `a` of type `t` and `b` of type `u`.
Only a shift takes two types. -/
def int_binop (op : Bop) (t : IntTy) (a : Int) (u : IntTy) (b : Int) : Outcome Val :=
  match op with
  | .OpShl =>
    if b < 0 || width t ≤ b then .ResPanic .ShiftLeftOverflow
    else .ResVal (.VInt t (cast_int t (a * 2 ^ b.toNat)))
  | .OpShr =>
    if b < 0 || width t ≤ b then .ResPanic .ShiftRightOverflow
    else .ResVal (.VInt t (a / 2 ^ b.toNat))
  | _ =>
    if t ≠ u then .ResStuck else
    match op with
    | .OpAdd => checked_int t (a + b) .AddOverflow
    | .OpSub => checked_int t (a - b) .SubtractOverflow
    | .OpMul => checked_int t (a * b) .MultiplyOverflow
    | .OpDiv =>
      if b = 0 then .ResPanic .DivideByZero
      else checked_int t (a.tdiv b) .DivideOverflow
    | .OpRem =>
      if b = 0 then .ResPanic .RemainderByZero
      else if signed_ty t && a = low_int t && b = -1 then .ResPanic .RemainderOverflow
      else .ResVal (.VInt t (a.tmod b))
    | .OpBitAnd => .ResVal (bitwise t (· &&& ·) a b)
    | .OpBitOr => .ResVal (bitwise t (· ||| ·) a b)
    | .OpBitXor => .ResVal (bitwise t (· ^^^ ·) a b)
    | .OpEq => .ResVal (.VBool (a = b))
    | .OpNe => .ResVal (.VBool (a ≠ b))
    | .OpLt => .ResVal (.VBool (a < b))
    | .OpGt => .ResVal (.VBool (b < a))
    | .OpLe => .ResVal (.VBool (a ≤ b))
    | .OpGe => .ResVal (.VBool (b ≤ a))
    | _ => .ResStuck

/-! ## Operators -/

/-- Which element of an array a pointer leads to, and the array. -/
def Pointer.position (p : Pointer) : Option (Pointer × Nat) :=
  match p.path.getLast?, p.elems with
  | some (.TupleIdx i), none => some ({ p with path := p.path.dropLast, tag := 0 }, i)
  | _, _ => none

/-- `RL_Events.eval_bop`. Not in Isabelle: raw pointers are equal if they lead to
the same place, whatever their tags; pointers into the same array have an
order. -/
def eval_bop (op : Bop) : Val → Val → Outcome Val
  | .VInt t a, .VInt u b => int_binop op t a u b
  | .VBool a, .VBool b => match op with
    | .OpAnd | .OpBitAnd => .ResVal (.VBool (a && b))
    | .OpOr | .OpBitOr => .ResVal (.VBool (a || b))
    | .OpBitXor | .OpNe => .ResVal (.VBool (a != b))
    | .OpEq => .ResVal (.VBool (a == b))
    | .OpLt => .ResVal (.VBool (!a && b))
    | .OpLe => .ResVal (.VBool (!a || b))
    | .OpGt => .ResVal (.VBool (a && !b))
    | .OpGe => .ResVal (.VBool (a || !b))
    | _ => .ResStuck
  | .VUnit, .VUnit => match op with
    | .OpEq => .ResVal (.VBool true)
    | .OpNe => .ResVal (.VBool false)
    | _ => .ResStuck
  | a, b =>
    let same := match a, b with
      | .VPtr p, .VPtr q => some ({ p with tag := 0 } == { q with tag := 0 })
      | .VAddr m k _, .VAddr n l _ => some (m == n && k == l)
      | .VPtr _, .VAddr .. | .VAddr .., .VPtr _ => some false
      | _, _ => none
    match op, same with
    | .OpEq, some r => .ResVal (.VBool r)
    | .OpNe, some r => .ResVal (.VBool !r)
    | _, _ => match a, b with
      | .VPtr p, .VPtr q => match p.position, q.position with
        | some (x, i), some (y, j) => if x == y then int_binop op .Usize i .Usize j else .ResStuck
        | _, _ => .ResStuck
      | _, _ => .ResStuck

/-- `RL_Events.eval_uop`. -/
def eval_uop : Uop → Val → Outcome Val
  | .OpNeg, .VInt t a => if signed_ty t then checked_int t (-a) .NegateOverflow else .ResStuck
  | .OpNot, .VInt t a => .ResVal (.VInt t (cast_int t (-a - 1)))
  | .OpNot, .VBool b => .ResVal (.VBool !b)
  | _, _ => .ResStuck

/-- `e as t`, for an integer type `t`. -/
def eval_cast (t : IntTy) : Val → Outcome Val
  | .VInt _ a => .ResVal (.VInt t (cast_int t a))
  | .VBool b => .ResVal (.VInt t (if b then 1 else 0))
  | _ => .ResStuck

/-- `RL_Events.literal_val`, but not for strings, which are references. An integer literal out of
the range of its type is stuck (the checker rejects it); in Isabelle it panics. -/
def literal_val : Ty → Lit → Outcome Val
  | .TyInt t, .LInt n _ => if in_range t n then .ResVal (.VInt t n) else .ResStuck .Invalid
  | .TyInt .U8, .LByte b => .ResVal (.VInt .U8 b.toNat)
  | .TyBool, .LBool b => .ResVal (.VBool b)
  | .TyUnit, .LUnit => .ResVal .VUnit
  | _, _ => .ResStuck

end RustLight
