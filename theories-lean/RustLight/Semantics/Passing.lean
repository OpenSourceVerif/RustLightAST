import RustLight.Semantics.Bytes

/-!
# Calls through function pointers of another type

Isabelle has nothing of this. A function pointer may be cast to one with other types. A call
through it is defined if each argument and the result are passed in the same way for both
types; then the bytes are taken for a value of the other type. The rules are those of the
documentation of `fn` pointers in the standard library, as Miri checks them.
-/

namespace RustLight

/-- Nothing is passed for a value of the type, and this is so for all targets. -/
def passes_nothing (ge : Genv) : Nat → Ty → Bool
  | 0, _ => false
  | k + 1, t => match t with
    | .TyUnit | .TyPhantom _ => true
    | .TyTuple ts => ts.all (passes_nothing ge k)
    | .TyArray u _ => passes_nothing ge k u
    | .TyAdt p us => p.resolved_path.any fun q =>
      let opts := repr_of ge q
      !opts.c && opts.align.all (· = 1) && (ge.adt_table.lookup q matches some (.IStruct _ _ _ _ _ _)) &&
        (applied_ctor ge q us).any (·.2.1.all (passes_nothing ge k))
    | _ => false

/-- The type is a pointer that is never null, perhaps in a struct with nothing else. -/
def never_null (ge : Genv) (t : Ty) : Bool :=
  (layout ge t).any fun l => l.size = 8 && l.niche == some { offset := 0, size := 8, first := 1, last := 2 ^ 64 - 1 }

/-- The type of the only part with bytes of a `repr(transparent)` type, and the type `T` in an
`Option<T>` or an enum like it where `None` is the null pointer. -/
def passed_as (ge : Genv) (t : Ty) : Option Ty :=
  let empty := fun (u : Ty) => (layout ge u).any fun l => l.size = 0 && l.align = 1
  let only := fun (ts : List Ty) => match ts.filter (!empty ·) with
    | [] => some (ts.headD .TyUnit)
    | [u] => some u
    | _ => none
  match t with
  | .TyLib .MaybeUninit u | .TyLib .ManuallyDrop u | .TyLib .Cell u | .TyLib .UnsafeCell u => some u
  | .TyAdt p us => do
    let q ← p.resolved_path
    let types := fun (r : PathId) => (applied_ctor ge r us).map (·.2.1)
    match ge.adt_table.lookup q with
    | some (.IEnum _ _ _ _ _ vs) => match ← vs.mapM fun (n, _) => types (q ++ [n]) with
      | [ts] => if (repr_of ge q).transparent then only ts else none
      | [ts, us] =>
        let (some_, none_) := if us.all empty then (ts, us) else (us, ts)
        if none_.all empty then (only some_).filter (never_null ge) else none
      | _ => none
    | _ => if (repr_of ge q).transparent then only (← types q) else none
  | _ => none

/-- What a pointer leads to. -/
def pointer_target : Ty → Option Ty
  | .TyRef _ _ u | .TyPtr _ u | .TyBox u | .TyRc u | .TyLib .NonNull u => some u
  | _ => none

/-- The names of a `repr(C)` struct and of its fields, and their types. In C two structs in different
files are the same if all these are. -/
def c_struct (ge : Genv) : Ty → Option ((SymId × List Member) × List Ty)
  | .TyAdt p us => do
    let q ← p.resolved_path
    let (fs, ts, _) ← applied_ctor ge q us
    if (repr_of ge q).c && (ge.adt_table.lookup q matches some (.IStruct _ _ _ _ _ _)) then
      some ((last_name q, field_members fs), ts)
    else none
  | _ => none

/-- Values of the two types are passed in the same way. -/
def same_passing (ge : Genv) : Nat → Ty → Ty → Bool
  | 0, _, _ => false
  | k + 1, t, u =>
    if same_ty t u || passes_nothing ge (k + 1) t && passes_nothing ge (k + 1) u then true
    else match passed_as ge t, passed_as ge u with
      | some t, _ => same_passing ge k t u
      | none, some u => same_passing ge k t u
      | none, none => match pointer_target t, pointer_target u with
        | some a, some b =>
          let length := fun (t : Ty) => t matches .TySlice _ | .TyStr
          !is_fat a && !is_fat b || length a && length b
        | none, none => match t, u with
          | .TyInt i, .TyInt j => width i = width j && signed_ty i = signed_ty j
          | .TyChar, .TyInt .U32 | .TyInt .U32, .TyChar | .TyFn _ _ _, .TyFn _ _ _ => true
          | _, _ => match c_struct ge t, c_struct ge u with
            | some (names, ts), some (others, us) => names == others && (ts.zip us).all fun (t, u) => same_passing ge k t u
            | _, _ => false
        | _, _ => false

/-- Calls with these conventions are the same. -/
def same_calls (a b : Abi) : Bool := (a == .Rust) == (b == .Rust)

/-- A function with the parameters `ps` and the result `r` may be called as one with the
arguments `ts` and the result `u`. -/
def callable_as (ge : Genv) (ps : List Ty) (r : Ty) (ts : List Ty) (u : Ty) : Bool :=
  let same := fun t u => same_passing ge (type_fuel ge t + type_fuel ge u) t u
  ps.length = ts.length && (ts.zip ps).all (fun (t, p) => same t p) && same r u

end RustLight
