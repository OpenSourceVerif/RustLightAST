import RustLight.Elab.Env

/-!
# Constants

Isabelle does not have this file. The values that are needed before anything runs: the lengths
of arrays and the discriminants of enums. They are computed from integers and truth values, by
operators, constants, `if`, `const fn` and the sizes of types; a loop or a variable that
changes is not supported.
-/

namespace RustLight

/-! ## Integers -/

def int_ty_bits : IntTy → Nat
  | .U8 | .I8 => 8
  | .U16 | .I16 => 16
  | .U32 | .I32 => 32
  | .U64 | .I64 | .Usize | .Isize => 64
  | .U128 | .I128 => 128

def signed_int_ty (i : IntTy) : Bool := [.I8, .I16, .I32, .I64, .I128, .Isize].contains i

def int_in_range (i : IntTy) (n : Int) : Bool :=
  let low : Int := if signed_int_ty i then -(2 ^ (int_ty_bits i - 1)) else 0
  low ≤ n && n < low + 2 ^ int_ty_bits i

/-- The literal has the type; `neg`: it is the operand of a minus. -/
def lit_in_range (neg : Bool) : Ty → Lit → Bool
  | .TyInt i, .LInt n suffix => (suffix == none || suffix == some i) &&
      if neg then signed_int_ty i && int_in_range i (-n) else int_in_range i n
  | _, _ => false

def lit_type (hint : Option Ty) : Lit → Option Ty
  | .LInt n suffix =>
    let t := Ty.TyInt (match suffix with
      | some i => i
      | none => match hint with
        | some (.TyInt i) => i
        | _ => .I32)
    if lit_in_range false t (.LInt n suffix) then some t else none
  | .LBool _ => some .TyBool
  | .LUnit => some .TyUnit
  | .LByte _ => some (.TyInt .U8)
  | _ => none

def is_shift (op : Bop) : Bool := op == .OpShl || op == .OpShr

/-- The number of type `i` with the low bits of `n`. -/
def wrap_int (i : IntTy) (n : Int) : Int :=
  if signed_int_ty i then n.bmod (2 ^ int_ty_bits i) else n % 2 ^ int_ty_bits i

/-- An operator on numbers of type `i`; `none` if it overflows. -/
def const_binop (i : IntTy) (op : Bop) (x y : Int) : Option Int :=
  let bits := fun (f : Nat → Nat → Nat) =>
    let low := fun (n : Int) => (n % 2 ^ int_ty_bits i).toNat
    some (wrap_int i (f (low x) (low y)))
  let checked := fun n => if int_in_range i n then some n else none
  match op with
  | .OpAdd => checked (x + y)
  | .OpSub => checked (x - y)
  | .OpMul => checked (x * y)
  | .OpDiv => if y == 0 then none else checked (x.tdiv y)
  | .OpRem => if y == 0 then none else checked (x.tmod y)
  | .OpBitAnd => bits (· &&& ·)
  | .OpBitOr => bits (· ||| ·)
  | .OpBitXor => bits (· ^^^ ·)
  | .OpShl => if 0 ≤ y && y < int_ty_bits i then some (wrap_int i (x * 2 ^ y.toNat)) else none
  | .OpShr => if 0 ≤ y && y < int_ty_bits i then some (x / 2 ^ y.toNat) else none
  | _ => none

/-- The type of the discriminants of the enum `p`. -/
def discriminant_type (ge : Genv) (p : PathId) : IntTy := (repr_of ge p).int.getD .Isize

/-- The numbers of the variants, `none` for one that is not known: a number that is not
written is the one before it and one, or 0 for the first. -/
def number_variants (vs : List (SymId × Fields)) (value : SymId → Option (Option Int)) : List (SymId × Option Int) :=
  (vs.foldl (fun (found, next) (n, _) =>
    let d := (value n).getD next
    (found ++ [(n, d)], d.map (· + 1))) (([], some 0) : List (SymId × Option Int) × Option Int)).1

/-! ## Values -/

def show_path (ge : Genv) (p : PathId) : String :=
  "::".intercalate (path_names ge.symbols (p.filter (!names_block ge.symbols ·)))

/-- The value of a constant expression: a number with its type, if the expression tells it,
or a truth value. -/
inductive ConstVal
  | Num (i : Option IntTy) (n : Int)
  | Truth (b : Bool)
  deriving Repr, BEq, Inhabited

/-- A value, or why there is none. -/
abbrev Const := Except String

def CONST_TYPES : String := "E0308: mismatched types in a constant"
def CONST_UNSUPPORTED : String := "a constant expression of this form is not supported"
def CONST_FAILS : String := "E0080: the evaluation of a constant fails"
def CONST_GENERIC : String := "a parameter of the function or the type around may not be used in the length of an array"
def CONST_CYCLE : String := "E0391: a constant or the size of a type depends on itself"

/-- The value where one of type `want` is asked for. -/
def typed_value (want : Option IntTy) : ConstVal → Const ConstVal
  | .Num none n => match want with
    | some i => if int_in_range i n then .ok (.Num want n) else .error "a literal is out of range for its type"
    | none => .ok (.Num none n)
  | .Num (some i) n => if want.any (· != i) then .error CONST_TYPES else .ok (.Num (some i) n)
  | .Truth b => if want.isSome then .error CONST_TYPES else .ok (.Truth b)

def usize_value (n : Nat) : ConstVal := .Num (some .Usize) n

def const_binary (want : Option IntTy) (op : Bop) : ConstVal → ConstVal → Const ConstVal
  | .Num i x, .Num j y =>
    let u := i.orElse fun _ => if is_shift op then none else j
    if !is_shift op && i.isSome && j.isSome && i != j then .error CONST_TYPES
    else match op with
      | .OpEq => .ok (.Truth (x == y))
      | .OpNe => .ok (.Truth (x != y))
      | .OpLt => .ok (.Truth (x < y))
      | .OpLe => .ok (.Truth (x ≤ y))
      | .OpGt => .ok (.Truth (y < x))
      | .OpGe => .ok (.Truth (y ≤ x))
      | _ => match const_binop ((u.orElse fun _ => want).getD .I32) op x y with
        | some n => .ok (.Num u n)
        | none => .error CONST_FAILS
  | .Truth a, .Truth b => match op with
    | .OpAnd | .OpBitAnd => .ok (.Truth (a && b))
    | .OpOr | .OpBitOr => .ok (.Truth (a || b))
    | .OpEq => .ok (.Truth (a == b))
    | .OpNe | .OpBitXor => .ok (.Truth (a != b))
    | _ => .error CONST_UNSUPPORTED
  | _, _ => .error CONST_TYPES

/-- The methods of integers that are `const fn`, as far as they are known here. -/
def const_method (name : String) (i : Option IntTy) (x : Int) (ys : List Int) : Const ConstVal :=
  let checked := fun (n : Int) => if int_in_range (i.getD .I32) n then Except.ok (ConstVal.Num i n) else .error CONST_FAILS
  let up := fun (y : Int) => (x + y - 1) / y
  match name, ys with
  | "pow", [y] => if 128 < y && 1 < x then .error CONST_FAILS else checked (x ^ y.toNat)
  | "div_ceil", [y] => if x < 0 || y ≤ 0 then .error CONST_FAILS else checked (up y)
  | "next_multiple_of", [y] => if x < 0 || y ≤ 0 then .error CONST_FAILS else checked (up y * y)
  | "next_power_of_two", [] => checked (x.toNat.nextPowerOfTwo)
  | "is_power_of_two", [] => .ok (.Truth (x.toNat.isPowerOfTwo))
  | _, _ => .error CONST_UNSUPPORTED

/-- `u32::MAX` and the like. -/
def integer_limit (tab : Symtab) (p : PathId) : Option ConstVal :=
  match path_names tab p with
  | [t, name] => do
    let i ← int_types.lookup t
    let bits := int_ty_bits i
    match name with
    | "MAX" => some (.Num (some i) (2 ^ (if signed_int_ty i then bits - 1 else bits) - 1))
    | "MIN" => some (.Num (some i) (if signed_int_ty i then -(2 ^ (bits - 1)) else 0))
    | "BITS" => some (.Num (some .U32) bits)
    | _ => none
  | _ => none

/-- The integer type that a written type is. -/
def written_int : Nat → Genv → PathId → Ty → Option IntTy
  | 0, _, _, _ => none
  | k + 1, ge, m, t => match t with
    | .TyInt i => some i
    | .TyAdt p [] => do
      let q ← lookup_item ge ge.alias_table m p.written_path
      written_int k ge q.dropLast (← ge.alias_table.lookup q)
    | _ => none

/-- The associated constant `t::n` of a type without parameters, written in the module `m`:
where its value stands, its type and its value. -/
def assoc_constant (ge : Genv) (m p : PathId) : Option (Genv × PathId × Ty × Expr) := do
  let t ← match p.dropLast with
    | [] => none
    | [s] => if symbol_name ge.symbols s == "Self" then ge.self_type else some (.TyAdt (source_path [s]) [])
    | q => some (.TyAdt (source_path q) [])
  let owner ← impl_owner ge m t
  let value := fun (ge : Genv) (m : PathId) (f : FnDecl) => do
    let .mk [] (some e) := f.body | none
    if f.sig.is_value && f.sig.gparams.isEmpty then some (ge, m, ← f.sig.ret, e) else none
  if let some (inner, m, f) := function_context ge (owner ++ [last_name p]) then value inner m f
  else
    let found := ge.impl_table.filterMap fun (m, i) => match i with
      | .IImpl _ [] (some _) t _ fs =>
        if impl_owner ge m t != some owner then none
        else (fs.find? (function_name · == last_name p)).map fun f => (m, t, f)
      | _ => none
    match found with
    | [(m, t, f)] => value { ge with block_functions := [], self_type := some t } m f
    | _ => none

/-! ## Expressions -/

mutual

/-- The length of an array as an expression. -/
def length_expr : Ty → Expr
  | .TyConst n => .mk (.ELit (.LInt n none)) none
  | .TyCalc f ts => .mk (match f, length_exprs ts with
      | .Op op, [a, b] => .EBinOp op a b
      | .Not, [a] => .EUnOp .OpNot a
      | .Cast i, [a] => .ECast a (.TyInt i)
      | .Of p, _ => .ECall (.mk (.EPath (source_path p) ts) none) [] []
      | .Call p, es => .ECall (.mk (.EPath (source_path p) []) none) [] es
      | .Method n, a :: es => .EMethod a n [] es none
      | _, _ => .EPanic none) none
  | .TyAdt p _ => .mk (.EPath p []) none
  | _ => .mk (.EPanic none) none

def length_exprs : List Ty → List Expr
  | [] => []
  | t :: ts => length_expr t :: length_exprs ts

end

/-- The value of an expression, as far as it can be told without running anything. `env` are
the variables of a `const fn`, `want` is the integer type that is asked for. -/
def const_value : Nat → Genv → PathId → List (SymId × ConstVal) → Option IntTy → Expr → Const ConstVal
  | 0, _, _, _, _, _ => .error CONST_CYCLE
  | k + 1, ge, m, env, want, e => do
    let sub := const_value k ge m env
    let int_type := written_int (ge.alias_table.length + 1)
    let number := fun want e => do
      match ← sub want e with
      | .Num i n => return (i, n)
      | .Truth _ => throw CONST_TYPES
    let constant := fun (p : PathId) => match lookup_item ge ge.const_table m p with
      | none => assoc_constant ge m p
      | some q => do
        let (t, e) ← ge.const_table.lookup q
        let (ge, m) := item_context ge q
        some (ge, m, t, e)
    let variant := fun (p : PathId) => do
      let q ← lookup_item ge ge.ctor_table m p
      let .IEnum _ _ _ _ _ vs ← ge.adt_table.lookup q.dropLast | none
      let i := discriminant_type ge q.dropLast
      let value := fun e => match const_value k ge q.dropLast.dropLast [] (some i) e with
        | .ok (.Num _ n) => some n
        | _ => none
      let written := (ge.enum_values.lookup q.dropLast).getD []
      let d ← (number_variants vs fun n => (written.lookup n).map value).lookup (last_name q)
      d.map fun n => (some i, n)
    let named := fun (p : PathId) => do
      if let [n] := p then
        if let some v := env.lookup n then return v
        if (ge.const_params.lookup n).isSome then throw CONST_GENERIC
      match constant p with
      | some (ge, m, t, e) =>
        let i := int_type ge m t
        typed_value i (← const_value k { ge with const_params := [] } m [] i e)
      | none => match integer_limit ge.symbols p with
        | some v => return v
        | none => throw s!"E0425: cannot find the constant `{show_path ge p}`"
    let path := fun (e : Expr) => match e.kind with
      | .EVar (.Raw n) | .EVar (.Global n _) => some [n]
      | .EPath p [] => some p.written_path
      | _ => none
    let call := fun (p : PathId) (ts : List Ty) (args : List Expr) => do
      match std_item ge m p, ts, args with
      | some ["mem", "size_of"], [t], [] => return usize_value (← ge.size_at m t).1
      | some ["mem", "align_of"], [t], [] => return usize_value (← ge.size_at m t).2
      | _, _, _ =>
        let q := (match p with
          | [n] => local_fn_path ge n
          | _ => none).orElse fun _ => lookup_item ge ge.fn_table m p
        let some (inner, at_, f) := q.bind (function_context ge) | throw CONST_UNSUPPORTED
        if !f.sig.is_const then throw "E0015: a constant calls a function that is not `const`"
        if !f.sig.gparams.isEmpty || !ts.isEmpty || f.sig.args.length != args.length then throw CONST_UNSUPPORTED
        let inner := { inner with const_params := [] }
        let vs ← (f.sig.args.zip args).mapM fun ((p, t), e) => do
          let i := int_type inner at_ t
          let v ← typed_value i (← sub i e)
          match p with
          | .PRawIdent n | .PVar .Shared (.Raw n) => return (n, v)
          | _ => throw CONST_UNSUPPORTED
        let i := f.sig.ret.bind (int_type inner at_)
        typed_value i (← const_value k inner at_ vs i (.mk (.EBlock f.body) none))
    match path e with
    | some p => named p
    | none => match e.kind with
      | .ELit (.LInt n i) => typed_value i (.Num none n) >>= typed_value want
      | .ELit (.LByte b) => return .Num (some .U8) b.toNat
      | .ELit (.LBool b) => return .Truth b
      | .EUnOp .OpNeg a => match a.kind with
        | .ELit (.LInt n i) => do
          let i := i.orElse fun _ => want
          if i.all signed_int_ty then typed_value i (.Num none (-n)) else throw CONST_UNSUPPORTED
        | _ => do
          let (i, n) ← number want a
          if i.all signed_int_ty then const_binary want .OpSub (.Num i 0) (.Num i n) else throw CONST_UNSUPPORTED
      | .EUnOp .OpNot a => do
        match ← sub want a with
        | .Truth b => return .Truth (!b)
        | .Num i n => return .Num i (wrap_int ((i.orElse fun _ => want).getD .I32) (-1 - n))
      | .EBinOp op a b => do
        let compares := [.OpEq, .OpNe, .OpLt, .OpLe, .OpGt, .OpGe].contains op
        let x ← sub (if compares then none else want) a
        match op, x with
        | .OpAnd, .Truth false | .OpOr, .Truth true => return x
        | _, _ =>
          let other := match x with
            | .Num (some i) _ => some i
            | _ => if compares then none else want
          const_binary want op x (← sub (if is_shift op then none else other) b)
      | .ECast a t => do
        let some i := int_type ge m t | throw CONST_UNSUPPORTED
        let discriminant := (path a).bind fun p => if (constant p).isSome then none else variant p
        let (j, n) ← match a.kind, discriminant with
          | _, some d => pure d
          | .ELit (.LChar c), _ => pure (some .U32, (c : Int))
          | _, _ => do
            match ← sub none a with
            | .Num j n => pure (j, n)
            | .Truth b => pure (some .U8, if b then 1 else 0)
        if j.isNone then typed_value (some i) (.Num none n) else return .Num (some i) (wrap_int i n)
      | .EIf c a (some b) => do
        match ← sub none c with
        | .Truth true => sub want (.mk (.EBlock a) none)
        | .Truth false => sub want b
        | _ => throw CONST_TYPES
      | .EBlock (.mk ss tail) | .EConst (.mk ss tail) | .EUnsafe (.mk ss tail) => do
        let (ge, m) := enter_block ge m (.mk ss tail)
        match ss, tail with
        | [], some e => const_value k ge m env want e
        | s :: ss, _ => do
          let env ← match s with
            | .SLet p t (some e) => do
              let i := t.bind (int_type ge m)
              let v ← typed_value i (← const_value k ge m env i e)
              match p with
              | .PRawIdent n | .PVar .Shared (.Raw n) => pure ((n, v) :: env)
              | _ => throw CONST_UNSUPPORTED
            | .SLocalFn _ | .SLocalItem _ => pure env
            | _ => throw CONST_UNSUPPORTED
          const_value k ge m env want (.mk (.EBlock (.mk ss tail)) none)
        | _, _ => throw CONST_UNSUPPORTED
      | .ECall f ts args => match f.kind, path f with
        | .EPath p us, _ => call p.written_path (us ++ ts) args
        | _, some p => call p ts args
        | _, _ => throw CONST_UNSUPPORTED
      | .EMethod a n [] args _ => do
        let name := symbol_name ge.symbols n
        match if name == "len" && args.isEmpty then (path a).bind constant else none with
        | some (_, _, .TyArray _ n, _) => return usize_value n
        | some (ge, m, .TyArrayOf _ n, _) => const_value k ge m [] (some .Usize) (length_expr n)
        | _ => do
          let (i, x) ← number none a
          let ys ← args.mapM fun e => do return (← number (if name == "pow" then some .U32 else i) e).2
          const_method name i x ys
      | _ => throw CONST_UNSUPPORTED

/-- Enough for a constant that does not depend on itself. -/
def const_fuel : Nat := 400

/-- The value of an integer of type `i` in the module `m`. -/
def const_int (ge : Genv) (m : PathId) (i : IntTy) (e : Expr) : Const Int := do
  match ← typed_value (some i) (← const_value const_fuel ge m [] (some i) e) with
  | .Num _ n => return n
  | .Truth _ => throw CONST_TYPES

/-! ## The length of an array -/

/-- The length `n` that is written in the module `m`. The parameter `const N: usize` of the
function around is one, but what is computed from it is not. -/
def const_length (ge : Genv) (m : PathId) (n : Ty) : Const Nat := do
  let parameter := match n with
    | .TyAdt ⟨[v], _⟩ [] => ge.const_params.lookup v
    | _ => none
  match n, parameter with
  | .TyConst n, _ | _, some n => return n
  | _, _ =>
    let self := replace_types fun t => if t == .TySelf then ge.self_type else none
    return (← const_int ge m .Usize (length_expr (self n))).toNat

mutual

/-- The lengths in a written type that are not numbers. -/
def written_lengths : Ty → List Ty
  | .TyArrayOf t n => n :: written_lengths t
  | .TyCalc f ts => [.TyCalc f ts]
  | .TyRef _ _ t | .TyPtr _ t | .TyBox t | .TyRc t | .TySlice t | .TyArray t _ | .TyPhantom t | .TyLib _ t
  | .TyContainer _ _ t => written_lengths t
  | .TyTuple ts | .TyAdt _ ts => written_lengths_of ts
  | .TyDynFn ts t | .TyFn _ ts t => written_lengths_of ts ++ written_lengths t
  | _ => []

def written_lengths_of : List Ty → List Ty
  | [] => []
  | t :: ts => written_lengths t ++ written_lengths_of ts

end

/-- What is wrong with a length in a written type, where `names` are the parameters. -/
def length_error (ge : Genv) (m : PathId) (names : List TyvarId) (t : Ty) : Option String :=
  let ge := { ge with const_params := names.map (·, 0) ++ ge.const_params }
  (written_lengths t).findSome? fun n => match const_length ge m n with
    | .ok _ => none
    | .error why => some why

end RustLight
