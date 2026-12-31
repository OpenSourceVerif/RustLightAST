import RustLight.Semantics.Memory

/-!
# Reading, borrowing and matching by type

The first part of `theories/semantics/RL_Semantics.thy`: what depends on the type
of a place, and matching a value against a pattern.
-/

namespace RustLight

/-! ## Transfer -/

/-- The target of a reference or a `Box`, which has to be there when it is used as a place. For the
target of a raw pointer this is only so when it is accessed. -/
def there (p : Pointer) : Act Pointer := do
  let _ ← peek_place p
  return p

/-- The part `f` of the value at a place. This is no access: only the way from the place to the
part has to be in the storage. -/
def part_place (p : Pointer) (f : Member) : Act Pointer := do
  let q := p.sub f
  let live ← look (·.live p.root)
  if p.view.isNone && live then return q
  match ← look (·.place p), ← look (·.place q) with
  | some (_, o), some (t, i) => do
    let (size, _) ← look (·.extent p.root)
    if i != o && (!live || o < 0 || i < 0 || size < o || size < i) then stuck (← look (·.why p))
    if !live || (← look (·.peek p)).isSome then return q
    -- The value is not all there.
    return { ← look (·.pointer_at p.root p.tag t i) with misaligned := p.misaligned }
  | _, _ => return q

/-! ## References -/

/-- A type whose values are arrays or parts of them. -/
def array_type : Ty → Bool
  | .TySlice _ | .TyArray _ _ | .TyStr => true
  | _ => false

/-- The target of a pointer to a cell with a slice in it is a slice of cells. -/
def cells_of_slice : Ty → Ty
  | .TyLib .Cell (.TySlice t) => .TySlice (.TyLib .Cell t)
  | .TyLib .UnsafeCell (.TySlice t) => .TySlice (.TyLib .UnsafeCell t)
  | t => t

/-- `&` or `&mut` to the value of type `t` at a place, which may still be a hole. -/
def make_ref (ge : Genv) (m : Mut) (t : Ty) (p : Pointer) : Act Val := do
  let t := cells_of_slice t
  if ← look (·.no_reference t) then stuck .Invalid
  return .VRef m (← reborrow m none (frozen_parts ge (type_fuel ge t) t) p)

mutual

/-- There is a reference or a `Box` in the value that `f` holds for. What a closure has
captured is not looked at, nor what is in a union. -/
def any_borrow (f : Pointer → Bool) : Val → Bool
  | .VRef _ p | .VBox p => f p
  | .VTuple vs | .VCtor _ _ vs => any_borrow_list f vs
  | .VStruct _ _ fs => any_borrow_fields f fs
  | .VRefCell _ v => any_borrow f v
  | _ => false

def any_borrow_list (f : Pointer → Bool) : List Val → Bool
  | [] => false
  | v :: vs => any_borrow f v || any_borrow_list f vs

def any_borrow_fields (f : Pointer → Bool) : List (SymId × Val) → Bool
  | [] => false
  | (_, v) :: fs => any_borrow f v || any_borrow_fields f fs

end

def has_pointer : Val → Bool := any_borrow fun _ => true

/-- The references and boxes in a value of type `t`, made again, as after every copy
or move of it. So a raw pointer that was made from one of them before is not the
way to its target any more. `slot`: the value becomes an argument of the call that this
slot stands for. -/
def retag_with (ge : Genv) (slot : Option Nat) : Nat → Ty → Val → Act Val
  | 0, _, v => return v
  | k + 1, t, v =>
    let again := fun (m : Mut) (owner : Bool) (u : Ty) (p : Pointer) =>
      reborrow m (slot.map ({ slot := some ·, owner })) (frozen_parts ge (type_fuel ge u) u) p
    let parts := fun (ts : List Ty) (vs : List Val) => (ts.zip vs).mapM fun (t, v) => retag_with ge slot k t v
    if !has_pointer v then return v
    else match t, v with
      | .TyRef _ m u, .VRef _ p => do return .VRef m (← again m false u p)
      | .TyBox u, .VBox p => do return .VBox (← again .Mut true u p)
      | .TyTuple ts, .VTuple vs => do return .VTuple (← parts ts vs)
      | .TyArray u _, .VTuple vs => do return .VTuple (← vs.mapM (retag_with ge slot k u))
      | .TyAdt _ us, .VCtor c n vs => match (applied_ctor ge (c.path ++ [n]) us).orElse fun _ => applied_ctor ge c.path us with
        | some (_, ts, _) => do return .VCtor c n (← parts ts vs)
        | none => stuck
      | .TyAdt _ us, .VStruct c q fs => match applied_ctor ge q us with
        | some (_, ts, _) => do return .VStruct c q ((fs.map (·.1)).zip (← parts ts (fs.map (·.2))))
        | none => stuck
      | .TyLib .Cell u, .VTuple [v] | .TyLib .UnsafeCell u, .VTuple [v] => do
        return .VTuple [← retag_with ge slot k u v]
      | .TyLib .RefCell u, .VRefCell n v => do return .VRefCell n (← retag_with ge slot k u v)
      | _, _ => return v

def retag (ge : Genv) (slot : Option Nat) (t : Ty) (v : Val) : Act Val := retag_with ge slot (type_fuel ge t) t v

/-- A value was written to a place. References in it that lead to the storage of that
place must have survived this. -/
def check_written (ge : Genv) (t : Ty) (p : Pointer) (v : Val) : Act Unit :=
  if any_borrow (·.root == p.root) v then do let _ ← retag ge none t v else pure ()

/-- The value of type `t` at a place, copied or moved. The type of a callable does not
tell which, its value does. -/
def take_value (ge : Genv) (t : Ty) (p : Pointer) : Act Val :=
  match t with
  | .TyDynFn _ _ => do
    let v ← read_place p
    if callable_copy v then return v else move_place p
  | .TyArray _ 0 => if p.misaligned then stuck .Align else return .VTuple []
  | _ => if builtin_copy ge t then read_place p else move_place p

/-- `RL_Execute.transfer`: the same, with new borrows for the references in it. -/
def transfer (ge : Genv) (t : Ty) (p : Pointer) : Act Val := do retag ge none t (← take_value ge t p)

/-! ## Following pointers -/

/-- A type that a field access goes through: references, `Box`, `Rc`, and the
types of the library that implement `Deref`. -/
def is_pointer : Ty → Bool
  | .TyRef _ _ _ | .TyBox _ | .TyRc _ => true
  | .TyLib k _ => [.Ref, .RefMut, .ManuallyDrop, .Vec].contains k
  | _ => false

/-- What the pointer at a place leads to, if anything. What is in a `ManuallyDrop` is a part of it. -/
def deref_place (p : Pointer) : Act Pointer := do
  match ← peek_place p with
  | .VManual _ => return p.sub (.TupleIdx 0)
  | _ => do follow (← read_place p)

/-- The reference that a function of the library such as `Deref::deref` or `Index::index` gives
to the place `p` of type `t`, or gets as an argument. The place is used as `m` says. -/
def lend (ge : Genv) (m : Mut) (t : Ty) (p : Pointer) : Act Pointer :=
  reborrow m (some { slot := none }) (frozen_parts ge (type_fuel ge t) t) p

/-- Write `v`, of type `t`, which is an argument of the function that writes: references in it are
protected until this has returned, so they may not lead to what is written. -/
def write_argument (ge : Genv) (t : Ty) (p : Pointer) (v : Val) : Act Unit :=
  if any_borrow (·.root == p.root) v then
    local_scope { fuel := 0, user := fun _ => none } do
      let i ← next_slot
      let _ ← alloc_slot .TyUnit .Moved
      let _ ← retag ge (some i) t v
      write_place p v
  else write_place p v

/-- Go on with a new reference to the place `p`, which is protected until then, as the argument of a
call is. -/
def while_lent (ge : Genv) (p : Pointer) (a : Pointer → Act Unit) : Act Unit :=
  local_scope { fuel := 0, user := fun _ => none } do
    let i ← next_slot
    let _ ← alloc_slot .TyUnit .Moved
    guarded_call do
      let t ← target_type p
      a (← reborrow .Mut (some { slot := i }) (frozen_parts ge (type_fuel ge t) t) p)

/-- What the pointer of type `t` at a place leads to, which is used as `m` says. Only references,
raw pointers and `Box` are followed by the compiler itself; for the others a function of the
library is called, which makes a new reference. -/
def deref_as (ge : Genv) (m : Mut) (t : Ty) (p : Pointer) : Act Pointer := do
  let q ← there (← deref_place p)
  match t with
  | .TyRc u | .TyLib .Ref u => lend ge .Shared u q
  | .TyLib .Vec u => lend ge m (.TySlice u) q
  | .TyLib _ u => lend ge m u q
  | _ => return q

/-- Follow the pointers from a place of type `t` until `stop` holds of the type
(`RL_Execute.callable_place`, `RL_Semantics.auto_field`). -/
def follow_until (ge : Genv) (m : Mut) (stop : Ty → Bool) (t : Ty) (p : Pointer) : Act Pointer :=
  if stop t || !is_pointer t then return p else match t with
    | .TyLib .Vec _ => deref_as ge m t p
    | .TyRef _ _ u | .TyBox u | .TyRc u | .TyLib _ u => do follow_until ge m stop u (← deref_as ge m t p)
    | _ => return p

/-- The same up to a type that is not a pointer. -/
def follow_all (ge : Genv) (m : Mut) : Ty → Pointer → Act Pointer := follow_until ge m (fun _ => false)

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
  | none => match (← look (·.peek p)).bind array_length, ← look (·.place p) with
    | some n, _ | none, some (.TyArray _ n, _) => return (p, 0, n)
    | none, _ => return (p, 0, ← require_v (array_length (← peek_place p)))

def index_value : Val → Act Nat
  | .VInt .Usize i => return i.toNat
  | _ => stuck

/-- `RL_Execute.checked_index_place`: the element `i` of the array or slice at a
place. -/
def checked_index_place (p : Pointer) (i : Val) : Act Pointer := do
  let i ← index_value i
  let (q, start, n) ← array_at p
  if i < n then part_place q (.TupleIdx (start + i)) else emit (.ResPanic (.IndexOutOfBounds i n))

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

/-- The field `f` of type `u` of the value of type `t` at a place. The field of a union is
whatever is at the start of it. -/
def field_place (ge : Genv) (t : Ty) (p : Pointer) (f : Member) (u : Ty) : Act Pointer := do
  if union_type ge t then do
    let (_, o) ← require_v (← look (·.place p))
    return { ← look (·.pointer_at p.root p.tag u o) with misaligned := p.misaligned }
  else part_place p f

/-- The union of type `t` with the value `v` of a field of type `u`. -/
def make_union (t u : Ty) (v : Val) : Act Val := do
  let adt ← require_v (adt_of t)
  let size ← require_v (← look fun m => size_of m.ge t)
  let bs ← require_v (← look (·.encode u v))
  return .VUnion adt (bs ++ List.replicate (size - bs.length) .Uninit)

/-! ## Patterns -/

/-- `RL_Semantics.binding_plan`: the variables of a pattern, each with its type,
the place it is for, and the mode of its binding. -/
abbrev BindingPlan := List (Name × Ty × Pointer × Option Mut)

/-- The value of a literal. That of a string is a reference to its storage. -/
def literal (t : Ty) (l : Lit) : Act Val :=
  match l with
  | .LStr bs | .LByteStr bs => do
    modify_mem (·.with_literal bs)
    let n ← require_v (← look (·.literals.lookup bs))
    let elems := match t with
      | .TyRef _ _ (.TyArray _ _) => none
      | _ => some (0, bs.length)
    return .VRef .Shared { root := .StaticCell n, elems }
  | _ => emit (literal_val t l)

/-- `RL_Semantics.literal_matches`. A string is compared by its bytes. -/
def literal_matches (t : Ty) (p : Pointer) (l : Lit) : Act Bool := do
  let v ← read_place p
  match l with
  | .LStr bs | .LByteStr bs => return (← read_place (← follow v)) == byte_array bs
  | _ => match literal_val t l with
    | .ResVal w => return v == w
    | _ => return false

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
    let positional := fun (p : Pointer) (ps : List Pat) (ts : List Ty) =>
      if ps.length ≠ ts.length then stuck
      else all_plans ((ps.zip ts).zipIdx.map fun ((q, u), i) => do sub q u (← part_place p (.TupleIdx i)))
    if structural_pat pat && is_ref t then match t with
      | .TyRef _ m u => do match_pattern ge k (adjust_binding mode m) pat u (← there (← deref_place p))
      | _ => stuck
    else match pat with
    | .PWild => return some []
    | .PVar _ x => return some [(x, t, p, mode)]
    | .PByRef m x => return some [(x, t, p, some m)]
    | .PAt _ x q => return (← sub q t p).map ((x, t, p, mode) :: ·)
    | .PLit l => return if ← literal_matches t p l then some [] else none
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
      | .TyTuple ts => positional p ps ts
      | .TyUnit => return some []
      | _ => stuck
    | .PCtor target ps => do
      let path ← require_v target.resolved_path
      let (fs, ts, _) ← require_v (ctor_for ge path t)
      let args ← require_v (ctor_pattern_args fs ps)
      if only_ctor path t then positional p args ts else match ← peek_place p with
      | .VCtor adt n _ =>
        if path == adt.path ++ [n] || path == adt.path then positional (p.enter n) args ts else return none
      | .VStruct _ _ _ => return none
      | v => stuck (no_variant ge t v)
    | .PStruct target pats _ => do
      let path ← require_v target.resolved_path
      let (fs, ts, _) ← require_v (ctor_for ge path t)
      let named := fun (p : Pointer) => match fs with
        | .FNamed gs =>
          let types := (gs.map fun (g : Vis × SymId × Ty) => g.2.1).zip ts
          all_plans (pats.map fun (n, pat) => do
            let u ← require_v (types.lookup n)
            sub pat u (← field_place ge t p (.NamedField n) u))
        | _ => return none
      if only_ctor path t then named p else match ← peek_place p with
      | .VStruct _ q _ => if path != q then return none else named (p.enter (last_name path))
      | .VCtor _ _ _ => return none
      | v => stuck (no_variant ge t v)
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
          all_plans (ps.zipIdx.map fun (x, i) => do sub x u (← part_place q (.TupleIdx (from_ + i))))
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
      | some m => do alloc_slot (.TyRef none m t) (.Alive (← make_ref ge m t p))
    return (x, q) :: (← guard_env ge plan)

/-- `RL_Semantics.commit_bindings`: the variables of a pattern get their values. -/
def commit_bindings (ge : Genv) : BindingPlan → Act Venv
  | [] => return []
  | (x, t, p, mode) :: plan => do
    let (u, v) ← match mode with
      | none => do pure (t, ← transfer ge t p)
      | some m => do pure (.TyRef none m t, ← make_ref ge m t p)
    let q ← alloc_slot u (.Alive v)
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
