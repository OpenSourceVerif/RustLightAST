import RustLight.Semantics.Memory

/-!
# Reading, borrowing and matching by type

The first part of `theories/semantics/RL_Semantics.thy`: what depends on the type
of a place, and matching a value against a pattern.
-/

namespace RustLight

/-! ## Transfer -/

/-- The value read as one of type `t`: raw pointers may be cast, so it may have
been written as a value of another type. This is known for integers of the same
size, `bool`, enums without fields, pointers, and `MaybeUninit` and
`ManuallyDrop`; for all other cases one has to look at the bytes, which there
are none of here. -/
def reinterpret (ge : Genv) : Ty → Val → Act Val
  | .TyInt i, .VInt j n =>
    if i = j then return .VInt j n else if width i = width j then return .VInt i (cast_int i n) else stuck
  | .TyInt i, .VBool b => if width i = 8 then return .VInt i (if b then 1 else 0) else stuck
  | .TyInt .Usize, .VAddr n => return .VInt .Usize n
  | .TyInt _, _ => stuck
  | .TyBool, .VBool b => return .VBool b
  | .TyBool, .VInt i n =>
    if width i ≠ 8 then stuck else if n = 0 || n = 1 then return .VBool (n = 1) else stuck .Invalid
  | .TyBool, _ => stuck
  | .TyAdt p us, .VInt _ n => match p.resolved_path.bind fun q => (ge.adt_table.lookup q).map (q, ·) with
    | some (q, .IEnum _ _ _ _ _ vs) =>
      if vs.any fun (_, fs) => !(field_types fs).isEmpty then stuck
      else match if n < 0 then none else vs[n.toNat]? with
        | some (c, _) => return .VCtor ⟨q, canon_tys us⟩ c []
        | none => stuck .Invalid
    | _ => stuck
  | .TyAdt p _, .VCtor c n vs => if p.resolved_path.any (· == c.path) then return .VCtor c n vs else stuck
  | .TyAdt p _, .VStruct c q fs => if p.resolved_path.any (· == c.path) then return .VStruct c q fs else stuck
  | .TyTuple _, .VTuple vs | .TyArray _ _, .VTuple vs => return .VTuple vs
  | .TyArray _ _, .VStr bs => return .VStr bs
  | .TyRef _ m _, .VPtr p => return .VRef m p
  | .TyRef _ _ _, .VAddr _ => stuck .Invalid
  | .TyPtr _ _, .VRef _ p => return .VPtr p
  | .TyPtr _ _, .VInt .Usize n => return .VAddr n.toNat
  | .TyBox _, .VPtr { root := .HeapCell h, path := [], elems := none, tag } => return .VBox h tag
  | .TyLib .MaybeUninit t, v | .TyLib .ManuallyDrop t, v => match v with
    | .VManual v => return .VManual v
    | v => do return .VManual (← reinterpret ge t v)
  | t, .VManual v => if intact v then reinterpret ge t v else stuck .Uninit
  | .TyAdt _ _, _ | .TyTuple _, _ | .TyArray _ _, _ => stuck
  | _, v => return v

/-- The place itself, which must be there. -/
def there (p : Pointer) : Act Pointer := do
  let _ ← peek_place p
  return p

/-! ## References -/

/-- The type has a cell in it, not counting what a pointer leads to. The type of a
callable does not say. The fuel is for the types in a type. -/
def has_cell (ge : Genv) : Nat → Ty → Bool
  | 0, _ => true
  | k + 1, t => match t with
    | .TyDynFn _ _ => true
    | .TyTuple ts => ts.any (has_cell ge k)
    | .TyArray u _ | .TySlice u | .TyLib .MaybeUninit u | .TyLib .ManuallyDrop u => has_cell ge k u
    | .TyLib .Cell _ | .TyLib .UnsafeCell _ | .TyLib .RefCell _ => true
    | .TyAdt p us => match p.resolved_path.bind (List.lookup · ge.adt_table) with
      | some (.IEnum _ _ _ _ _ vs) =>
        vs.any fun (n, _) => ((applied_ctor ge (p.resolved_path.getD [] ++ [n]) us).map (·.2.1)).any (·.any (has_cell ge k))
      | _ => ((applied_ctor ge (p.resolved_path.getD []) us).map (·.2.1)).any (·.any (has_cell ge k))
    | _ => false

/-- Enough for `has_cell`: a type is not a part of itself. -/
def type_fuel (ge : Genv) (t : Ty) : Nat := ty_size t + 8 * ge.adt_table.length + 8

/-- The parts of a value of type `t`, each with whether it is frozen behind a
shared reference: all but the content of cells is. An enum or an array with a
cell in it counts as one. -/
def frozen_parts (ge : Genv) : Nat → Ty → List (List Member × Bool)
  | 0, _ => [([], false)]
  | k + 1, t =>
    let under := fun (f : Member) (u : Ty) => (frozen_parts ge k u).map fun (q, b) => (f :: q, b)
    if !has_cell ge (k + 1) t then [([], true)]
    else match t with
      | .TyTuple ts => ts.zipIdx.flatMap fun (u, i) => under (.TupleIdx i) u
      | .TyLib .MaybeUninit u | .TyLib .ManuallyDrop u => under (.TupleIdx 0) u
      | .TyAdt p us => match p.resolved_path.bind (applied_ctor ge · us) with
        | some (.FNamed gs, ts, _) => ((gs.map fun (g : Vis × SymId × Ty) => g.2.1).zip ts).flatMap fun (n, u) => under (.NamedField n) u
        | some (_, ts, _) => ts.zipIdx.flatMap fun (u, i) => under (.TupleIdx i) u
        | none => [([], false)]
      | _ => [([], false)]

/-- A type whose values are arrays or parts of them. -/
def array_type : Ty → Bool
  | .TySlice _ | .TyArray _ _ | .TyStr => true
  | _ => false

/-- `&` or `&mut` to the value of type `t` at a place, which may still be a hole. A
string literal is its own reference, and so is a part of it. -/
def make_ref (ge : Genv) (m : Mut) (t : Ty) (p : Pointer) : Act Val := do
  match ← peek_place p, array_type t with
  | .VStr bs, true => return .VStr bs
  | _, array =>
    if p.behind && !array then stuck .Bounds
    else return .VRef m (← reborrow m none (frozen_parts ge (type_fuel ge t) t) p)

mutual

/-- There is a reference or a `Box` in the value. -/
def has_pointer : Val → Bool
  | .VRef _ _ | .VBox _ _ => true
  | .VTuple vs | .VCtor _ _ vs => any_pointer vs
  | .VStruct _ _ fs => any_field_pointer fs
  | _ => false

def any_pointer : List Val → Bool
  | [] => false
  | v :: vs => has_pointer v || any_pointer vs

def any_field_pointer : List (SymId × Val) → Bool
  | [] => false
  | (_, v) :: fs => has_pointer v || any_field_pointer fs

end

/-- The references and boxes in a value of type `t`, made again, as after every copy
or move of it. So a raw pointer that was made from one of them before is not the
way to its target any more. `slot`: the value becomes the argument in this slot.
What a closure has captured keeps its tags, as the types are not known. -/
def retag_with (ge : Genv) (slot : Option Nat) : Nat → Ty → Val → Act Val
  | 0, _, v => return v
  | k + 1, t, v =>
    let again := fun (m : Mut) (owner : Bool) (u : Ty) (p : Pointer) =>
      reborrow m (slot.map ({ slot := ·, owner })) (frozen_parts ge (type_fuel ge u) u) p
    let parts := fun (ts : List Ty) (vs : List Val) => (ts.zip vs).mapM fun (t, v) => retag_with ge slot k t v
    if !has_pointer v then return v
    else match t, v with
      | .TyRef _ m u, .VRef _ p => do return .VRef m (← again m false u p)
      | .TyBox u, .VBox h tag => do return .VBox h (← again .Mut true u { root := .HeapCell h, tag }).tag
      | .TyTuple ts, .VTuple vs => do return .VTuple (← parts ts vs)
      | .TyArray u _, .VTuple vs => do return .VTuple (← vs.mapM (retag_with ge slot k u))
      | .TyAdt _ us, .VCtor c n vs => match (applied_ctor ge (c.path ++ [n]) us).orElse fun _ => applied_ctor ge c.path us with
        | some (_, ts, _) => do return .VCtor c n (← parts ts vs)
        | none => stuck
      | .TyAdt _ us, .VStruct c q fs => match applied_ctor ge q us with
        | some (_, ts, _) => do return .VStruct c q ((fs.map (·.1)).zip (← parts ts (fs.map (·.2))))
        | none => stuck
      | _, _ => return v

def retag (ge : Genv) (slot : Option Nat) (t : Ty) (v : Val) : Act Val := retag_with ge slot (type_fuel ge t) t v

/-- `RL_Execute.transfer`: the value of type `t` at a place, copied or moved. The
type of a callable does not tell which, its value does. The copy of a byte
string literal is an array. -/
def transfer (ge : Genv) (t : Ty) (p : Pointer) : Act Val :=
  match t with
  | .TyDynFn _ _ => do
    let v ← read_place p
    if callable_copy v then return v else move_place p
  | .TyArray _ 0 => return .VTuple []
  | .TyArray _ _ => do
    match ← (if builtin_copy ge t then read_place p else move_place p) with
    | .VStr bs => return .VTuple (bs.map fun b => .VInt .U8 b.toNat)
    | v => retag ge none t v
  | _ => do retag ge none t (← reinterpret ge t (← if builtin_copy ge t then read_place p else move_place p))

/-! ## Following pointers -/

/-- A type that a field access goes through: references, `Box`, `Rc`, and the
types of the library that implement `Deref`. -/
def is_pointer : Ty → Bool
  | .TyRef _ _ _ | .TyBox _ | .TyRc _ => true
  | .TyLib k _ => [.Ref, .RefMut, .ManuallyDrop, .Vec].contains k
  | _ => false

/-- What the pointer at a place leads to, if anything. The literal at a place is
its own target; what is in a `ManuallyDrop` is a part of it. -/
def deref_place (p : Pointer) : Act Pointer := do
  match ← peek_place p with
  | .VManual _ => return p.sub (.TupleIdx 0)
  | _ => match ← read_place p with
    | .VStr _ => return p
    | v => follow v

/-- Follow the pointers from a place of type `t` until `stop` holds of the type
(`RL_Execute.callable_place`, `RL_Semantics.auto_field`). -/
def follow_until (stop : Ty → Bool) (t : Ty) (p : Pointer) : Act Pointer :=
  if stop t || !is_pointer t then return p else match t with
    | .TyRef _ _ u | .TyBox u | .TyRc u | .TyLib _ u => do follow_until stop u (← there (← deref_place p))
    | _ => return p

/-- The same up to a type that is not a pointer. -/
def follow_all : Ty → Pointer → Act Pointer := follow_until (fun _ => false)

/-- The type at the end of the pointers. -/
def pointee_type : Ty → Ty
  | .TyRef _ _ u | .TyBox u | .TyRc u => pointee_type u
  | .TyLib .Vec u => .TySlice u
  | .TyLib k u => if is_pointer (.TyLib k u) then pointee_type u else .TyLib k u
  | t => t

/-- The array around the array or slice at a place, its first element there, and
the number of elements. -/
def array_at (p : Pointer) : Act (Pointer × Nat × Nat) := do
  match p.elems with
  | some (start, n) => return ({ p with elems := none }, start, n)
  | none => return (p, 0, ← require_v (array_length (← peek_place p)))

def index_value : Val → Act Nat
  | .VInt .Usize i => return i.toNat
  | _ => stuck

/-- `RL_Execute.checked_index_place`: the element `i` of the array or slice at a
place. -/
def checked_index_place (p : Pointer) (i : Val) : Act Pointer := do
  let i ← index_value i
  let (q, start, n) ← array_at p
  if i < n then return q.sub (.TupleIdx (start + i)) else emit (.ResPanic (.IndexOutOfBounds i n))

/-- The elements `lo..hi` or `lo..=hi` of the array or slice at a place. -/
def range_place (p : Pointer) (k : RangeK) (lo hi : Option Val) : Act Pointer := do
  let lo ← match lo with
    | some v => index_value v
    | none => pure 0
  let hi ← hi.mapM index_value
  let (q, start, n) ← array_at p
  let stop := match hi with
    | none => n
    | some hi => if k == .Closed then hi + 1 else hi
  if n < lo then emit (.ResPanic (.RangeStart lo n))
  else if n < stop then emit (.ResPanic (.RangeEnd (hi.getD n) n))
  else if stop < lo then emit (.ResPanic (.RangeOrder lo stop))
  else return { q with elems := some (start + lo, stop - lo) }

/-! ## Patterns -/

/-- `RL_Semantics.binding_plan`: the variables of a pattern, each with its type,
the place it is for, and the mode of its binding. -/
abbrev BindingPlan := List (Name × Ty × Pointer × Option Mut)

/-- `RL_Semantics.literal_matches`. -/
def literal_matches (t : Ty) (v : Val) (l : Lit) : Bool :=
  match literal_val t l with
  | .ResVal w => v == w
  | _ => false

def literal_int (t : Ty) (l : Lit) : Option Int :=
  match literal_val t l with
  | .ResVal (.VInt _ n) => some n
  | _ => none

/-- `RL_Semantics.first_plan`. -/
def first_plan {α : Type} (test : α → Act (Option BindingPlan)) : List α → Act (Option BindingPlan)
  | [] => return none
  | p :: ps => do
    match ← test p with
    | some bs => return some bs
    | none => first_plan test ps

/-- All of the tests, from left to right, until one fails. (Isabelle goes on after
a failure; that makes no difference.) -/
def all_plans : List (Act (Option BindingPlan)) → Act (Option BindingPlan)
  | [] => return some []
  | a :: as => do
    match ← a with
    | none => return none
    | some bs => return (← all_plans as).map (bs ++ ·)

/-- The constructor is that of a struct, whose values all have it. -/
def only_ctor (path : PathId) : Ty → Bool
  | .TyAdt p _ => p.resolved_path == some path
  | _ => false

/-- `RL_Semantics.match_pattern_with`: whether the value of type `t` at `p` matches,
and the bindings. It is stuck if the pattern does not fit the value. Finding out
the variant of an enum does not count as an access. What the type tells is not
looked at: the value may have been moved. -/
def match_pattern (ge : Genv) : Nat → Option Mut → Pat → Ty → Pointer → Act (Option BindingPlan)
  | 0, _, _, _, _ => emit .ResTimeout
  | k + 1, mode, pat, t, p =>
    let sub := match_pattern ge k mode
    let positional := fun (ps : List Pat) (ts : List Ty) =>
      if ps.length ≠ ts.length then stuck
      else all_plans ((ps.zip ts).zipIdx.map fun ((q, u), i) => sub q u (p.sub (.TupleIdx i)))
    if structural_pat pat && is_ref t then match t with
      | .TyRef _ m u => do match_pattern ge k (adjust_binding mode m) pat u (← there (← deref_place p))
      | _ => stuck
    else match pat with
    | .PWild => return some []
    | .PVar _ x => return some [(x, t, p, mode)]
    | .PAt _ x q => return (← sub q t p).map ((x, t, p, mode) :: ·)
    | .PLit l => return if literal_matches t (← read_place p) l then some [] else none
    | .PRange lo kind hi => do
      match ← read_place p with
      | .VInt _ n =>
        let within := lo.all (fun l => (literal_int t l).any (· ≤ n)) &&
          hi.all fun h => (literal_int t h).any fun b => if kind == .Closed then n ≤ b else n < b
        return if within then some [] else none
      | _ => stuck
    | .PRef _ q => match t with
      | .TyRef _ _ u => do sub q u (← there (← deref_place p))
      | _ => stuck
    | .PTuple ps => match t with
      | .TyTuple ts => positional ps ts
      | .TyUnit => return some []
      | _ => stuck
    | .PCtor target ps => do
      let path ← require_v target.resolved_path
      let (fs, ts, _) ← require_v (ctor_for ge path t)
      let args ← require_v (ctor_pattern_args fs ps)
      if only_ctor path t then positional args ts else match ← peek_place p with
      | .VCtor adt n _ => if path == adt.path ++ [n] || path == adt.path then positional args ts else return none
      | .VStruct _ _ _ => return none
      | v => stuck (if v == .VHole then .Uninit else .Unknown)
    | .PStruct target pats _ => do
      let path ← require_v target.resolved_path
      let (fs, ts, _) ← require_v (ctor_for ge path t)
      let named := fun (_ : Unit) => match fs with
        | .FNamed gs =>
          let types := (gs.map fun (g : Vis × SymId × Ty) => g.2.1).zip ts
          all_plans (pats.map fun (n, pat) => do sub pat (← require_v (types.lookup n)) (p.sub (.NamedField n)))
        | _ => return none
      if only_ctor path t then named () else match ← peek_place p with
      | .VStruct _ q _ => if path != q then return none else named ()
      | .VHole => stuck .Uninit
      | _ => return none
    | .POr ps => first_plan (sub · t p) ps
    -- Lean only. The variable of `rest @ ..` stands for the elements in between.
    | .PSlice before rest after => do
      let (u, slice) ← match t with
        | .TySlice u => pure (u, true)
        | .TyArray u _ => pure (u, false)
        | _ => stuck
      let (q, start, n) ← match t, p.elems with
        | .TyArray _ n, none => pure (p, 0, n)
        | _, _ => array_at p
      let least := before.length + after.length
      if n < least || (rest.isNone && least < n) then return none
      else do
        let elements := fun (ps : List Pat) (from_ : Nat) =>
          all_plans (ps.zipIdx.map fun (x, i) => sub x u (q.sub (.TupleIdx (from_ + i))))
        let some first ← elements before start | return none
        let some last ← elements after (start + n - after.length) | return none
        let middle : Pointer := { q with elems := some (start + before.length, n - least) }
        let bind := match rest with
          | some (some x, _) => [(x, if slice then .TySlice u else .TyArray u (n - least), middle, mode)]
          | _ => []
        return some (first ++ bind ++ last)
    | .PRawIdent _ | .PAssocUnit _ _ _ => stuck

/-- Enough fuel for `match_pattern`. -/
def pat_fuel (p : Pat) (t : Ty) : Nat := pat_size p + ty_size t + 1

abbrev Venv := List (Name × Pointer)

/-- `RL_Semantics.guard_env`: what a guard sees of the variables. It runs before
anything is moved, and reads the parts of the scrutinee in place, or through a
reference to them. -/
def guard_env (ge : Genv) : BindingPlan → Act Venv
  | [] => return []
  | (x, t, p, mode) :: plan => do
    let q ← match mode with
      | none => pure p
      | some m => do alloc_slot (.Alive (← make_ref ge m t p))
    return (x, q) :: (← guard_env ge plan)

/-- `RL_Semantics.commit_bindings`: the variables of a pattern get their values. -/
def commit_bindings (ge : Genv) : BindingPlan → Act Venv
  | [] => return []
  | (x, t, p, mode) :: plan => do
    let v ← match mode with
      | none => transfer ge t p
      | some m => make_ref ge m t p
    let q ← alloc_slot (.Alive v)
    return (x, q) :: (← commit_bindings ge plan)

/-- `RL_Semantics.bind_value`: a pattern that always matches. -/
def bind_value (ge : Genv) (pat : Pat) (t : Ty) (p : Pointer) : Act Venv := do
  match ← match_pattern ge (pat_fuel pat t) none pat t p with
  | some plan => commit_bindings ge plan
  | none => stuck

mutual

/-- The alternatives of a pattern, without the `|` in it. -/
def pat_alternatives : Pat → List Pat
  | .POr ps => pats_or ps
  | .PAt m x p => (pat_alternatives p).map (.PAt m x)
  | .PRef m p => (pat_alternatives p).map (.PRef m)
  | .PTuple ps => (pats_alternatives ps).map .PTuple
  | .PCtor path (some ps) => (pats_alternatives ps).map (.PCtor path ∘ some)
  | .PStruct path fs rest => (field_alternatives fs).map (.PStruct path · rest)
  | .PSlice before rest after =>
    (pats_alternatives before).flatMap fun x => (pats_alternatives after).map fun y => .PSlice x rest y
  | p => [p]

def pats_or : List Pat → List Pat
  | [] => []
  | p :: ps => pat_alternatives p ++ pats_or ps

/-- One alternative for each of the patterns, in every way; the choice for the
last one changes fastest. -/
def pats_alternatives : List Pat → List (List Pat)
  | [] => [[]]
  | p :: ps => (pat_alternatives p).flatMap fun q => (pats_alternatives ps).map (q :: ·)

def field_alternatives : List (SymId × Pat) → List (List (SymId × Pat))
  | [] => [[]]
  | (n, p) :: fs => (pat_alternatives p).flatMap fun q => (field_alternatives fs).map ((n, q) :: ·)

end

end RustLight
