import RustLight.Elab.Discriminants
import RustLight.Memory.Values

/-!
# Layout

Size, alignment and the offsets of the parts of a type. Isabelle has none of this.

Memory holds values as trees, and most accesses follow the tree. The layout is
used where a program sees the bytes: `size_of`, a pointer that is cast to one to
another type, unions, addresses (`Memory/Encode.lean`, `Memory/Bytes.lean`).

Rust leaves the layout of most types open. This is the choice of rustc 1.94 for a
64 bit target (`compiler/rustc_abi/src/layout.rs`): fields are sorted by
alignment, and an enum keeps its variant in values that a field cannot have, if
that is smaller (a *niche*). `Option<&T>` is as big as `&T` in all versions.
-/

namespace RustLight

/-! ## Niches -/

/-- A number in a type, of which only the values from `first` up to `last` are
valid. The range may go around the end of the numbers. -/
structure Niche where
  offset : Nat
  size : Nat
  first : Nat
  last : Nat
  deriving Repr, BEq, Inhabited

/-- How many values are not valid. -/
def Niche.free (n : Niche) : Nat :=
  let all := 2 ^ (8 * n.size)
  (n.first + all - n.last - 1) % all

/-- Take `count` of the values that are not valid: the first one, and the niche that
is left. -/
def Niche.reserve (n : Niche) (count : Nat) : Option (Nat × Niche) :=
  let all := 2 ^ (8 * n.size)
  let below := let first := (n.first + all - count) % all; (first, { n with first })
  let above := ((n.last + 1) % all, { n with last := (n.last + count) % all })
  if n.free < count then none
  else if n.last < n.first then some above
  else if n.first ≤ all - 1 - n.last then some (if count ≤ n.first then below else above)
  else
    let last := (n.last + count) % all
    some (if 1 ≤ last && last ≤ n.last then below else above)

/-! ## The layout of a type -/

structure Layout where
  size : Nat
  align : Nat := 1
  niche : Option Niche := none
  inhabited : Bool := true
  deriving Repr, BEq, Inhabited

/-- A niche with no value left is none. -/
def Niche.left (n : Niche) : Option Niche := if n.free = 0 then none else some n

def Layout.free (l : Layout) : Nat := (l.niche.map Niche.free).getD 0

def round_up (n align : Nat) : Nat := (n + align - 1) / align * align

/-- A number of `size` bytes that is its own alignment. -/
def number_layout (size : Nat) : Layout := { size, align := size }

/-- A number of which only some values are valid. -/
def range_layout (size first last : Nat) : Layout :=
  { size, align := size, niche := some { offset := 0, size, first, last } }

/-- The type of a pointer to it has a length, or a table of functions. -/
def is_fat : Ty → Bool
  | .TySlice _ | .TyStr => true
  | .TyDynFn ts _ => (callable_code ts).isNone
  | _ => false

/-- A pointer to a `t`; `nonnull`: it is never null. -/
def pointer_layout (nonnull : Bool) (t : Ty) : Layout :=
  { size := if is_fat t then 16 else 8, align := 8
    niche := if nonnull then some { offset := 0, size := 8, first := 1, last := 2 ^ 64 - 1 } else none }

/-- Where the fields stand: `Sized`: anywhere; `Tail`: the last one stays the last;
`Prefixed`: after a number that says which variant of an enum it is. -/
inductive Arrangement
  | Sized
  | Tail
  | Prefixed (size align : Nat)
  deriving BEq

/-- How often the number can be divided by 2, at most `k` times. -/
def halvings : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => if n % 2 = 0 then halvings k (n / 2) + 1 else 0

def lexicographic : List Nat → List Nat → Bool
  | x :: xs, y :: ys => x < y || (x == y && lexicographic xs ys)
  | _, _ => true

/-- The order of the fields in memory. `late`: with the niche as far back as
possible. -/
def field_order (opts : ReprOpts) (kind : Arrangement) (late : Bool) (fs : List Layout) : List (Nat × Layout) :=
  let fs := fs.zipIdx.map fun (l, i) => (i, l)
  let (movable, fixed) := if kind == .Tail then (fs.dropLast, fs.drop (fs.length - 1)) else (fs, [])
  if opts.c || opts.int.isSome || fs.length ≤ 1 then fs
  else
    let most_free := (movable.map (·.2.free)).foldl max 0
    let most_align := (movable.map (·.2.align)).foldl max 1
    let group := fun (l : Layout) => match opts.packed with
      | some p => min l.align p
      | none =>
        let by_size := halvings 64 (max l.align l.size)
        if most_free = 0 then by_size
        else if !late then min (halvings 64 most_align) by_size
        else if l.free = most_free then halvings 64 l.align else by_size
    let last := 2 ^ 200
    let key := fun (l : Layout) => match kind with
      | .Prefixed _ _ => [group l, l.free]
      | _ =>
        let offset := (l.niche.map (·.offset)).getD 0
        let behind := match l.niche with
          | some n => l.size - n.size - n.offset
          | none => last
        [last - group l, if late then l.free else last - l.free, if late then last - behind else offset]
    movable.mergeSort (fun a b => lexicographic (key a.2) (key b.2)) ++ fixed

/-- The fields one after the other: the layout, and the offsets in the order of the
declaration. -/
def place_fields (opts : ReprOpts) (kind : Arrangement) (late : Bool) (fs : List Layout) : Layout × List Nat :=
  let within := fun align => match opts.packed with
    | some p => min align p
    | none => align
  let (start, align) := match kind with
    | .Prefixed size align => (round_up size (within align), within align)
    | _ => (0, 1)
  let (size, align, niche, offsets) := (field_order opts kind late fs).foldl
    (fun (offset, align, niche, offsets) (i, l) =>
      let offset := round_up offset (within l.align)
      let here := l.niche.map fun n => { n with offset := n.offset + offset }
      let most := (niche.map Niche.free).getD 0
      let niche := if l.free > most || (late && l.niche.isSome && l.free = most) then here else niche
      (offset + l.size, max align (within l.align), niche, (i, offset) :: offsets))
    (start, align, (none : Option Niche), ([] : List (Nat × Nat)))
  let align := max align (opts.align.getD 1)
  ({ size := round_up size align, align, niche, inhabited := fs.all (·.inhabited) },
   (List.range fs.length).map fun i => (offsets.lookup i).getD 0)

/-- The layout of a struct, a tuple or a variant. A niche that is close to one of
the ends leaves more room for the other variants of an enum. -/
def fields_layout (opts : ReprOpts) (kind : Arrangement) (fs : List Layout) : Layout × List Nat :=
  let ends := fun (l : Layout) => match l.niche with
    | some n => (n.offset, l.size - n.offset - n.size)
    | none => (0, 0)
  let first := place_fields opts kind false fs
  let (before, behind) := ends first.1
  if first.1.niche.isNone || kind == .Tail || fs.length ≤ 1 || before = 0 || behind = 0 then first
  else
    let second := place_fields opts kind true fs
    let (before', behind') := ends second.1
    if min before' behind' < min before behind then second else first

/-! ## Enums -/

/-- How an enum tells its variant.

* `Single`: there is only this one;
* `Number`: the discriminant, as a number of `size` bytes;
* `Niche`: the variant `i` other than `rest` is the number `start + (i - first)`
  there, for `first ≤ i ≤ last`; any other number from `lo` up to `hi` stands for `rest`. This range may
  go around the end of the numbers. The numbers outside of it are not valid, nor is the one that would be
  for `rest`. -/
inductive Variation
  | Single (i : Nat)
  | Number (size : Nat)
  | Niche (offset size : Nat) (rest first last start : Nat) (lo hi : Nat)
  deriving Repr, BEq, Inhabited

/-- The least number of bytes for the discriminants from `lo` up to `hi`. -/
def discriminant_size (opts : ReprOpts) (lo hi : Int) : Nat :=
  match opts.int with
  | some i => width i / 8
  | none =>
    let least := if opts.c then 4 else 1
    let fits := fun n => if lo < 0 then -(2 ^ (8 * n - 1)) ≤ lo && hi < 2 ^ (8 * n - 1) else hi < (2 ^ (8 * n) : Int)
    ([1, 2, 4, 8, 16].find? fun n => least ≤ n && fits n).getD 16

/-- With a number in front of all variants. -/
def numbered_layout (opts : ReprOpts) (ds : List Int) (vs : List (List Layout)) : Layout × Variation × List (List Nat) :=
  let real := (ds.zip vs).filter fun (_, fs) => opts.c || fs.all (·.inhabited)
  let lo := (real.map (·.1)).foldl min ((real.map (·.1)).headD 0)
  let hi := (real.map (·.1)).foldl max ((real.map (·.1)).headD 0)
  let least := discriminant_size opts lo hi
  let prefix_align := if opts.c then (vs.flatten.map (·.align)).foldl max least else least
  let ls := vs.map (fields_layout opts (.Prefixed least prefix_align))
  let align := (ls.map (·.1.align)).foldl max 1
  let size := round_up ((ls.map (·.1.size)).foldl max 0) align
  -- The number may fill the gap up to the first field.
  let firsts := (vs.zip ls).filterMap fun (fs, _, offsets) =>
    ((fs.zip offsets).filter fun (l, _) => l.size ≠ 0 || l.align ≠ 1).foldl
      (fun (best : Option (Nat × Nat)) (l, o) => if best.any (·.2 ≤ o) then best else some (l.align, o)) none
  let room := (firsts.map (·.1)).foldl min 256
  let number := if opts.c || opts.int.isSome || room ≤ least || 16 < room then least else room
  let offsets := ls.map fun (_, os) => os.map fun o => if o ≤ least then max o (if o = least then number else o) else o
  let all := 2 ^ (8 * number)
  let size := if size ≤ least then round_up number align else size
  ({ size, align
     niche := Niche.left { offset := 0, size := number, first := (lo % all).toNat, last := (hi % all).toNat }
     inhabited := vs.any (·.all (·.inhabited)) }, .Number number, offsets)

/-- With the variant in a niche of the largest one. -/
def niche_layout (vs : List (List Layout)) : Option (Layout × Variation × List (List Nat)) := do
  let ls := vs.map (fields_layout {} .Sized)
  let align := (ls.map (·.1.align)).foldl max 1
  let rest := (ls.zipIdx.foldl (fun (best : Nat × Nat) (l, i) => if best.2 ≤ l.1.size then (i, l.1.size) else best) (0, 0)).1
  let absent := fun (fs : List Layout) => fs.any (!·.inhabited) && fs.all fun l => l.size = 0 && l.align = 1
  let told := vs.zipIdx.filterMap fun (fs, i) => if i ≠ rest && !absent fs then some i else none
  let first ← told.head?
  let last ← told.getLast?
  let (biggest, _) ← ls[rest]?
  let niche ← biggest.niche
  let (start, left) ← niche.reserve (last - first + 1)
  let size := round_up biggest.size align
  let offsets ← ls.zipIdx.mapM fun ((l, os), i) =>
    if i = rest || l.size ≤ niche.offset then some os
    else
      let behind := round_up (niche.offset + niche.size) l.align
      if behind + l.size ≤ size then some (os.map (· + behind)) else none
  some ({ size, align, niche := left.left }, .Niche niche.offset niche.size rest first last start left.first left.last, offsets)

/-- An enum by the discriminants and the fields of its variants: the layout, how it
tells the variant, and the offsets of the fields. -/
def enum_layout (opts : ReprOpts) (ds : List Int) (vs : List (List Layout)) : Layout × Variation × List (List Nat) :=
  let absent := fun (fs : List Layout) => fs.any (!·.inhabited) && fs.all fun l => l.size = 0 && l.align = 1
  let free := !opts.c && opts.int.isNone
  let present := vs.zipIdx.filter fun (fs, _) => !free || !absent fs
  match present with
  | [] => ({ size := 0, inhabited := false }, .Single 0, vs.map (·.map fun _ => 0))
  | [(fs, i)] =>
    if free then
      let (l, os) := fields_layout opts .Sized fs
      (l, .Single i, vs.zipIdx.map fun (gs, j) => if j = i then os else gs.map fun _ => 0)
    else numbered_layout opts ds vs
  | _ =>
    let numbered := numbered_layout opts ds vs
    match if free then niche_layout vs else none with
    | none => numbered
    | some other =>
      if other.1.size < numbered.1.size || (other.1.size = numbered.1.size && numbered.1.free < other.1.free) then other else numbered

/-- All fields at the start. The bytes may be anything, so there is no niche. -/
def union_layout (opts : ReprOpts) (fs : List Layout) : Layout :=
  let within := fun align => match opts.packed with
    | some p => min align p
    | none => align
  let align := max ((fs.map fun l => within l.align).foldl max 1) (opts.align.getD 1)
  { size := round_up ((fs.map (·.size)).foldl max 0) align, align }

/-! ## The parts of a type -/

/-- A part of a value: its step in the path, its type, its offset and its size. -/
structure Part where
  member : Member
  ty : Ty
  offset : Nat
  size : Nat
  deriving Repr, Inhabited

/-- What a value of a type consists of.

* `Leaf`: it has no parts;
* `Items`: elements of `size` bytes each;
* `Parts`: `make` puts the values of the parts together;
* `Variants`: for each variant its constructor, its discriminant and its parts. If the variant has no
  values, all that `make` gives is a hole;
* `Union`: the fields, all at the start. -/
inductive Shape
  | Leaf
  | Items (t : Ty) (size : Nat)
  | Parts (ps : List Part) (make : List Val → Val)
  | Variants (tag : Variation) (vs : List (SymId × Int × List Part × (List Val → Val)))
  | Union (adt : AdtId) (fs : List (Member × Ty))

/-- A struct from the values of its fields, or the variant `n` of an enum. -/
def constructor_of (adt : AdtId) (variant : Option SymId) (fs : Fields) (vs : List Val) : Val :=
  match fs with
  | .FNamed gs => .VStruct adt (adt.path ++ variant.toList) ((gs.map fun (g : Vis × SymId × Ty) => g.2.1).zip vs)
  | _ => .VCtor adt (variant.getD (last_name adt.path)) vs

/-- The members of the fields of a constructor. -/
def field_members (fs : Fields) : List Member :=
  match fs with
  | .FNamed gs => gs.map fun (g : Vis × SymId × Ty) => .NamedField g.2.1
  | .FTuple ts => (List.range ts.length).map .TupleIdx
  | .FUnit => []

def parts_from (ms : List Member) (ts : List Ty) (os : List Nat) (ls : List Layout) : List Part :=
  (ms.zip (ts.zip (os.zip ls))).map fun (m, t, o, l) => ⟨m, t, o, l.size⟩

/-- The layout of a type and what it consists of; `none` if the size is not known: a slice and a
`dyn Fn` have none. -/
def shape_of (ge : Genv) : Nat → Ty → Option (Layout × Shape)
  | 0, _ => none
  | k + 1, t =>
    let layout := fun (u : Ty) => (shape_of ge k u).map (·.1)
    let fields := fun (opts : ReprOpts) (kind : Arrangement) (ms : List Member) (ts : List Ty) (make : List Val → Val) => do
      let ls ← ts.mapM layout
      let (l, os) := fields_layout opts kind ls
      some (l, Shape.Parts (parts_from ms ts os ls) make)
    let inside := fun (u : Ty) (niche : Bool) (make : Val → Val) => do
      let l ← layout u
      some (if niche then l else { l with niche := none }, Shape.Parts [⟨.TupleIdx 0, u, 0, l.size⟩] fun vs => make (vs.headD .VHole))
    let leaf := fun (l : Layout) => some (l, Shape.Leaf)
    match t with
    | .TyUnit | .TyPhantom _ => leaf { size := 0 }
    | .TyNever => leaf { size := 0, inhabited := false }
    | .TyBool => leaf (range_layout 1 0 1)
    | .TyChar => leaf (range_layout 4 0 0x10ffff)
    | .TyInt i => leaf (number_layout (width i / 8))
    | .TyRef _ _ u | .TyBox u | .TyRc u => leaf (pointer_layout true u)
    | .TyPtr _ u => leaf (pointer_layout false u)
    | .TyFn _ _ _ => leaf (pointer_layout true .TyUnit)
    | .TyTuple ts => fields {} .Tail ((List.range ts.length).map .TupleIdx) ts .VTuple
    | .TyArray u n => do
      let l ← layout u
      some ({ size := n * l.size, align := l.align, niche := if n = 0 then none else l.niche, inhabited := n = 0 || l.inhabited },
        .Items u l.size)
    | .TyLib k u => match k with
      | .NonNull | .Weak => leaf (pointer_layout true u)
      | .Cell | .UnsafeCell => inside u false fun v => .VTuple [v]
      | .MaybeUninit => (inside u false .VMaybe).map fun (l, s) => ({ l with inhabited := true }, s)
      | .ManuallyDrop => inside u true .VManual
      | .RefCell => do
        let content ← layout u
        let (l, os) := fields_layout {} .Sized [number_layout 8, { content with niche := none }]
        some (l, .Parts [⟨.TupleIdx 0, .TyInt .Isize, os.headD 0, 8⟩, ⟨.TupleIdx 1, u, os.getD 1 0, content.size⟩] fun vs => match vs with
          | [.VInt _ n, v] => .VRefCell n v
          | _ => .VHole)
      | .Ref | .RefMut => leaf { pointer_layout true u with size := (pointer_layout true u).size + 8 }
      -- The capacity is at most `isize::MAX`.
      | .Vec => leaf { size := 24, align := 8, niche := some { offset := 0, size := 8, first := 0, last := 2 ^ 63 - 1 } }
      | .Layout => leaf { size := 16, align := 8, niche := some { offset := 0, size := 8, first := 1, last := 2 ^ 63 } }
    | .TyAdt p us => do
      let q ← p.resolved_path
      let adt : AdtId := ⟨q, canon_tys us⟩
      match ← ge.adt_table.lookup q with
      | .IStruct _ _ _ _ _ _ => do
        let (fs, ts, _) ← applied_ctor ge q us
        fields (repr_of ge q) .Sized (field_members fs) ts (constructor_of adt none fs)
      | .IUnion _ _ _ _ _ _ => do
        let (fs, ts, _) ← applied_ctor ge q us
        some (union_layout (repr_of ge q) (← ts.mapM layout), .Union adt ((field_members fs).zip ts))
      | .IEnum _ _ _ _ _ vs => do
        let ctors ← vs.mapM fun (n, _) => return (n, ← applied_ctor ge (q ++ [n]) us)
        let ls ← ctors.mapM fun (_, _, ts, _) => ts.mapM layout
        let ds := (discriminants ge q).map (·.2)
        let (l, tag, os) := enum_layout (repr_of ge q) ds ls
        some (l, .Variants tag ((ctors.zip (ds.zip (os.zip ls))).map fun ((n, fs, ts, _), d, os, ls) =>
          (n, d, parts_from (field_members fs) ts os ls, if ls.all (·.inhabited) then constructor_of adt (some n) fs else fun _ => .VHole)))
      | _ => none
    | .TyDynFn (.TyCode u :: _) _ => match ge.code_of u, u with
      | some (.Closure code), _ =>
        fields {} .Sized (code.names.map .NamedField) code.types fun vs => .VClosure code (code.names.zip vs)
      | some (.Function key), _ => some ({ size := 0 }, .Parts [] fun _ => .VFunction key)
      | none, .TyFn _ _ _ | none, .TyRef _ _ _ => shape_of ge k u
      | _, _ => none
    | _ => none

/-- Enough for the parts of a type, which is no part of itself. -/
def type_fuel (ge : Genv) (t : Ty) : Nat := ty_size t + 8 * ge.adt_table.length + 8 * ge.codes.length + 8

/-- Dropping a value of the type may do something. -/
def type_needs_drop (ge : Genv) (drops : AdtId → Bool) : Nat → Ty → Bool
  | 0, _ => true
  | k + 1, t => match t with
    | .TyBox _ | .TyRc _ => true
    | .TyDynFn ts _ => match callable_code ts, (callable_code ts).bind ge.code_of with
      | _, some (.Closure code) => code.types.any (type_needs_drop ge drops k)
      | some (.TyTuple _), _ | none, _ => true
      | _, _ => false
    | .TyLib l u => match l with
      | .Vec | .Weak | .Ref | .RefMut => true
      | .Cell | .UnsafeCell | .RefCell => type_needs_drop ge drops k u
      | _ => false
    | .TyAdt p us => p.resolved_path.any (fun q => drops ⟨q, canon_tys us⟩) ||
      match shape_of ge (k + 1) t with
      | some (_, .Parts ps _) => ps.any fun p => type_needs_drop ge drops k p.ty
      | some (_, .Variants _ vs) => vs.any fun (_, _, ps, _) => ps.any fun p => type_needs_drop ge drops k p.ty
      | _ => false
    | .TyTuple ts => ts.any (type_needs_drop ge drops k)
    | .TyArray u n => n ≠ 0 && type_needs_drop ge drops k u
    | .TySlice u => type_needs_drop ge drops k u
    | _ => false

/-- The type has a cell in it, not counting what a pointer leads to. A `dyn Fn` does not
say. The fuel is for the types in a type. -/
def has_cell (ge : Genv) : Nat → Ty → Bool
  | 0, _ => true
  | k + 1, t => match t with
    | .TyDynFn ts _ => match callable_code ts, (callable_code ts).bind ge.code_of with
      | _, some (.Closure code) => code.types.any (has_cell ge k)
      | some (.TyTuple _), _ | none, _ => true
      | _, _ => false
    | .TyTuple ts => ts.any (has_cell ge k)
    | .TyArray u _ | .TySlice u | .TyLib .MaybeUninit u | .TyLib .ManuallyDrop u => has_cell ge k u
    | .TyLib .Cell _ | .TyLib .UnsafeCell _ | .TyLib .RefCell _ => true
    | .TyAdt p us => match p.resolved_path.bind (List.lookup · ge.adt_table) with
      | some (.IEnum _ _ _ _ _ vs) =>
        vs.any fun (n, _) => ((applied_ctor ge (p.resolved_path.getD [] ++ [n]) us).map (·.2.1)).any (·.any (has_cell ge k))
      | _ => ((applied_ctor ge (p.resolved_path.getD []) us).map (·.2.1)).any (·.any (has_cell ge k))
    | _ => false

def union_type (ge : Genv) : Ty → Bool
  | .TyAdt p _ => p.resolved_path.any (is_union ge)
  | _ => false

def shape (ge : Genv) (t : Ty) : Option (Layout × Shape) := shape_of ge (type_fuel ge t) t

def layout (ge : Genv) (t : Ty) : Option Layout := (shape ge t).map (·.1)

def size_of (ge : Genv) (t : Ty) : Option Nat := (layout ge t).map (·.size)

mutual

/-- The type `!` is a part of the type. -/
def never_in : Ty → Bool
  | .TyNever => true
  | .TyTuple ts => any_never_in ts
  | .TyArray t _ => never_in t
  | _ => false

def any_never_in : List Ty → Bool
  | [] => false
  | t :: ts => never_in t || any_never_in ts

end

/-- The type has no values, or refers to one that has none. -/
def no_values (ge : Genv) : Ty → Bool
  | .TyRef _ _ u | .TyBox u => no_values ge u
  | t => (layout ge t).any (!·.inhabited)

end RustLight
