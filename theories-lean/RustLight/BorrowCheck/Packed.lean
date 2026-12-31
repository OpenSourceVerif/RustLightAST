import RustLight.BorrowCheck.Moves

/-!
# References to fields of packed structs

A field of a `repr(packed)` struct may be anywhere in memory. A reference to it is
refused (E0793) if its type has to be aligned better than the struct is. A type parameter
may be any type, and so it has no alignment here.
-/

namespace RustLight.BorrowCheck

/-- The alignment of the tag of an enum with these discriminants, by its size. -/
def tag_align (r : ReprOpts) (ds : List Int) : Nat :=
  match r.int with
  | some i => width i / 8
  | none =>
    let fits := fun (bits : Nat) => ds.all (fun d => 0 ≤ d && d < 2 ^ bits) ||
      ds.all fun d => -(2 ^ (bits - 1) : Int) ≤ d && d < 2 ^ (bits - 1)
    if r.c then if fits 32 then 4 else 8
    else if ds.length ≤ 1 then 1
    else if fits 8 then 1 else if fits 16 then 2 else if fits 32 then 4 else 8

/-- The alignment of a type, where it is known. The fuel is for the types in a type. -/
def type_align (ge : Genv) : Nat → RTy → Option Nat
  | 0, _ => none
  | k + 1, .mk c rs ts =>
    let greatest := fun (us : List RTy) => (us.mapM (type_align ge k)).map (·.foldl max 1)
    match c with
    | .Plain (.TyInt i) => some (width i / 8)
    | .Plain .TyChar => some 4
    | .Plain _ | .Phantom => some 1
    | .Ref _ | .Ptr _ | .Box | .Rc | .Lib .NonNull | .Lib .Weak | .Lib .Vec | .Lib .Layout | .Lib .Ref | .Lib .RefMut => some 8
    | .Tuple | .Array _ | .Slice | .Lib .Cell | .Lib .UnsafeCell | .Lib .MaybeUninit | .Lib .ManuallyDrop => greatest ts
    | .Lib .RefCell => (greatest ts).map (max 8)
    | .Fn f => if f.pointer then some 8 else if rs.isEmpty then greatest (ts.drop (f.arity + 1)) else none
    | .Param _ => none
    | .Adt p => do
      let fields ← greatest ((adt_ctors ge p).flatMap fun (_, q) => (ctor_fields ge q rs ts).map (·.2))
      let r := repr_of ge p
      let own := match ge.adt_table.lookup p with
        | some (.IEnum _ _ _ _ _ _) => max fields (tag_align r ((discriminants ge p).map (·.2)))
        | _ => fields
      return max (match r.packed with
        | some n => min own n
        | none => own) (r.align.getD 1)

/-- How far a place is aligned at least because of the packed structs around it, if there
are some: what is behind a pointer is in none. -/
def packing (ge : Genv) (l : Loan) : Option Nat :=
  let inside := (l.place.path.zip l.heads).reverse.takeWhile (·.1 != .Deref)
  let packs := inside.filterMap fun (x, t) => match x, (strip t).con with
    | .Field _ _, .Adt p => (repr_of ge p).packed
    | _, _ => none
  packs.min?

/-- The references to places that need not be aligned for them. -/
def packed_faults (ge : Genv) (g : Graph) : List Fault :=
  g.loans.toList.filterMap fun l => do
    if l.raw then none
    let pack ← packing ge l
    let t ← project_all ge (g.locals.getD l.place.root default).ty l.place.path
    let fuel := rty_size t + 8 * ge.adt_table.length + 8
    if (type_align ge fuel t).any (· ≤ pack) then none
    else some (err l.pos "E0793" s!"reference to {show_place ge g l.place}, a field of a packed struct that may not be aligned")

end RustLight.BorrowCheck
