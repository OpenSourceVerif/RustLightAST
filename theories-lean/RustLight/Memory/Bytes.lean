import RustLight.Memory.Encode

/-!
# Offsets and addresses

Isabelle has nothing of this. A pointer is a path. This file is the other view of the same memory:
a path as an offset, a storage as a row of bytes, a pointer as a number. It is made when a
program asks for it, and nothing of it is stored:

* `Mem.place` gives the type and the offset of the target of a pointer, and
  `Mem.pointer_at` the pointer to what is of a type at an offset;
* `Mem.bytes` and `Mem.write_bytes` read and change a range of bytes;
* `Mem.ways` tells the parts of the value that a range covers, for the aliasing
  rules.

So a program that never looks at bytes runs on trees alone.
-/

namespace RustLight

/-! ## Paths and offsets -/

mutual

/-- The types are the same, but for lifetimes and the way a path was written. -/
def same_ty : Ty → Ty → Bool
  | .TyRef _ m t, .TyRef _ n u => m == n && same_ty t u
  | .TyPtr m t, .TyPtr n u => m == n && same_ty t u
  | .TyLib k t, .TyLib l u => k == l && same_ty t u
  | .TyArray t m, .TyArray u n => m == n && same_ty t u
  | .TyBox t, .TyBox u | .TyRc t, .TyRc u | .TyPhantom t, .TyPhantom u | .TySlice t, .TySlice u
  | .TyCode t, .TyCode u => same_ty t u
  | .TyTuple ts, .TyTuple us => same_tys ts us
  | .TyDynFn ts t, .TyDynFn us u => same_tys ts us && same_ty t u
  | .TyFn a ts t, .TyFn b us u => a == b && same_tys ts us && same_ty t u
  | .TyAdt p ts, .TyAdt q us => p.resolved_path == q.resolved_path && same_tys ts us
  | t, u => t == u

def same_tys : List Ty → List Ty → Bool
  | [], [] => true
  | t :: ts, u :: us => same_ty t u && same_tys ts us
  | _, _ => false

end

/-- Follow a path in a value of type `t` at the offset `o`: the type, the value and
the offset of its end. An index may be outside of its array. -/
def walk (ge : Genv) : List Member → Ty → Option Val → Int → Option (Ty × Option Val × Int)
  | [], t, v, o => some (t, v, o)
  | f :: fs, t, v, o => match t, f with
    | .TyArray u _, .TupleIdx i => do
      let size ← if i = 0 then some 0 else size_of ge u
      walk ge fs u (v.bind (field_value · f)) (o + i * size)
    | _, _ => do
      let (_, s) ← shape_at ge t v
      let p ← (s.parts v).find? (·.member == f)
      walk ge fs p.ty (v.bind (field_value · f)) (o + p.offset)

/-- `offset_of!`: where a field, or a field of a field, begins in a value of the type. -/
def offset_of (ge : Genv) : List Member → Ty → Option Nat
  | [], _ => some 0
  | f :: fs, t => do
    let (u, o) ← match ← shape ge t with
      | (_, .Union _ us) => (us.lookup f).map (·, 0)
      | (_, s) => ((s.parts none).find? (·.member == f)).map fun p => (p.ty, p.offset)
    return o + (← offset_of ge fs u)

/-- A path to a value of type `t`, `n` bytes long, at the offset `o` of the value `v`
of type `u`. There is none to a part of an enum, as it may get another variant. -/
def locate (ge : Genv) (t : Ty) (n : Nat) : Nat → Ty → Option Val → Nat → Option (List Member)
  | 0, _, _, _ => none
  | k + 1, u, v, o =>
    if o = 0 && same_ty t u then some []
    else match shape_at ge u v with
      | some (l, .Items w size) =>
        let i := if size = 0 then 0 else o / size
        if i * size < l.size || (size = 0 && (u matches .TyArray _ (_ + 1))) then
          (locate ge t n k w (v.bind (field_value · (.TupleIdx i))) (o - i * size)).map (.TupleIdx i :: ·)
        else none
      | some (_, .Variants _ _) => none
      | some (_, s) => (s.parts v).findSome? fun p =>
        if p.offset ≤ o && o + n ≤ p.offset + p.size then
          (locate ge t n k p.ty (v.bind (field_value · p.member)) (o - p.offset)).map (p.member :: ·)
        else none
      | none => none

/-! ## The bytes of a storage -/

/-- The bytes of a storage from `o` on, where those that are no part of its value are the
ones that were kept aside. -/
def Mem.with_padding (m : Mem) (a : Address) (o : Nat) (bs : List AByte) : List AByte :=
  if m.padding.isEmpty then bs
  else bs.zipIdx.map fun (b, i) => match b with
    | .Uninit => (m.padding.lookup (a, o + i)).getD .Uninit
    | b => b

/-- `n` bytes from `o` on. -/
def Mem.bytes (m : Mem) (a : Address) (o : Int) (n : Nat) : Option (List AByte) := do
  let v ← m.root_value a
  let b ← m.block a
  if o < 0 then none
  else if n = 0 then some []
  else
    let x := around m.ge (type_fuel m.ge b.ty) b.ty v o.toNat n []
    let bs ← encode m.ge (type_fuel m.ge x.ty) x.ty x.value
    if x.offset + n ≤ bs.length then some (m.with_padding a o.toNat ((bs.drop x.offset).take n)) else none

def Mem.decode_with (m : Mem) (r : ByteReader) (t : Ty) (bs : List AByte) : Val :=
  RustLight.decode_with r m.ge (type_fuel m.ge t) t bs

/-- The value at the start of the path of a pointer; `r`: how pointers are read. -/
def Mem.base_with (m : Mem) (r : ByteReader) (p : Pointer) : Option Val :=
  match p.view with
  | none => m.root_value p.root
  | some w => do
    let bs ← m.bytes p.root w.offset (← size_of m.ge w.ty)
    some (m.decode_with r w.ty bs)

/-- The type and the offset of the target of a pointer. Elements are an array. -/
def Mem.place (m : Mem) (p : Pointer) : Option (Ty × Int) := do
  let b ← m.block p.root
  let (t, o) := match p.view with
    | none => (b.ty, 0)
    | some w => (w.ty, w.offset)
  let (t, _, o) ← walk m.ge p.path t (if p.path.isEmpty then none else m.base_with plain_reader p) o
  match p.elems, t with
  | none, _ => some (t, o)
  | some (start, n), .TyArray u _ => some (.TyArray u n, o + start * (← if start = 0 then some 0 else size_of m.ge u))
  | _, _ => none

/-- The pointer to a value of type `t` at the offset `o` of a storage: to a part of
that type, if there is one. -/
def Mem.pointer_at (m : Mem) (a : Address) (tag : Tag) (t : Ty) (o : Int) : Pointer :=
  let found := if o < 0 then none else do
    let b ← m.block a
    let n := (size_of m.ge t).getD 0
    let find := fun t n => locate m.ge t n (type_fuel m.ge b.ty) b.ty (m.root_value a) o.toNat
    match find t n, t with
    | some path, _ => some ({ root := a, path, tag } : Pointer)
    -- An array may be a part of a longer one.
    | none, .TyArray u count => do
      let path ← find u (← size_of m.ge u)
      let .TupleIdx i ← path.getLast? | none
      let outer : Pointer := { root := a, path := path.dropLast, tag }
      match ← m.place outer with
      | (.TyArray w length, _) => if same_ty u w && i + count ≤ length then some { outer with elems := some (i, count) } else none
      | _ => none
    | none, _ => none
  found.getD { root := a, view := some ⟨o, t⟩, tag }

/-- The `n` elements of type `t` from the offset `o` on, as the target of a slice. -/
def Mem.slice_at (m : Mem) (a : Address) (tag : Tag) (t : Ty) (o : Int) (n : Nat) : Pointer :=
  let p := m.pointer_at a tag (.TyArray t n) o
  if p.elems.isSome then p else { p with elems := some (0, n) }

/-- The type and the offset at the end of a path from a value of type `t` at `o`, where
`names` tells the variants on the way; `d` is the length of the path so far. -/
def walk_variants (ge : Genv) (names : List (Nat × SymId)) : List Member → Nat → Ty → Int → Option (Ty × Int)
  | [], _, t, o => some (t, o)
  | f :: fs, d, t, o => do
    let (_, s) ← shape_at ge t none
    let part := fun (ps : List Part) => do
      let p ← ps.find? (·.member == f)
      walk_variants ge names fs (d + 1) p.ty (o + p.offset)
    match s, f with
    | .Items u size, .TupleIdx i => walk_variants ge names fs (d + 1) u (o + i * size)
    | .Parts ps _, _ => part ps
    | .Variants _ vs, _ => do
      let (_, _, ps, _) ← vs.find? (·.1 == (← names.lookup d))
      part ps
    | _, _ => none

/-- The enums on the path of a pointer have the variants that it was made for. -/
def Mem.in_its_variants (m : Mem) (p : Pointer) : Bool :=
  p.variants.isEmpty || match m.base_with plain_reader p with
    | none => true
    | some v => p.variants.all fun (d, n) => match project_value (p.path.take d) v with
      | none => false
      | some w => variant_name w == some n

/-- The pointer to the bytes that `p` was made for, also if an enum around them has got another
variant. -/
def Mem.same_bytes (m : Mem) (p : Pointer) : Pointer :=
  if m.in_its_variants p then p
  else (do
    let b ← m.block p.root
    let (t, o) := match p.view with
      | none => (b.ty, 0)
      | some w => (w.ty, w.offset)
    match ← walk_variants m.ge p.variants p.path 0 t o, p.elems with
    | (t, o), none => some (m.pointer_at p.root p.tag t o)
    | (.TyArray t _, o), some (start, n) => some (m.slice_at p.root p.tag t (o + start * (← size_of m.ge t)) n)
    | _, _ => none).getD p

/-- The pointer to the element `i` of the target of a slice, or to the end of it. -/
def Mem.element_at (m : Mem) (t : Ty) (p : Pointer) (i : Nat) : Pointer :=
  let (start, n) := p.elems.getD (0, 0)
  if i < n && p.view.isNone then { p with elems := none }.sub (.TupleIdx (start + i))
  else match m.place p, size_of m.ge t with
    | some (_, o), some size => m.pointer_at p.root p.tag t (o + i * size)
    | _, _ => p

/-- The pointer to the same address for a target of type `t`. If the offset is not
known, the result leads nowhere. -/
def Mem.retype (m : Mem) (t : Ty) (p : Pointer) : Pointer :=
  let p := m.same_bytes p
  let lost : Pointer := { root := p.root, view := some ⟨-1, t⟩, tag := p.tag }
  match t with
  | .TySlice _ | .TyStr =>
    let u := match t with
      | .TySlice u => u
      | _ => .TyInt .U8
    match m.place p with
    | some (.TyArray w n, o) => if same_ty u w then p.all_elements n else m.slice_at p.root p.tag u o n
    -- A cell with a slice in it, as a slice of cells.
    | some (.TyLib _ (.TyArray _ n), o) => m.slice_at p.root p.tag u o n
    | _ => lost
  | _ => match m.place p with
    | some (u, o) => if same_ty t u then p else m.pointer_at p.root p.tag t o
    | none => lost

/-- The value is a variant of an enum. -/
def is_variant (ge : Genv) : Val → Bool
  | .VCtor c n _ => n != last_name c.path || (ge.adt_table.lookup c.path matches some (.IEnum _ _ _ _ _ _))
  | .VStruct c q _ => q != c.path
  | _ => false

/-- The path leads into a variant of an enum. -/
def through_variant (ge : Genv) : List Member → Val → Bool
  | [], _ => false
  | f :: fs, v => is_variant ge v || (field_value v f).any (through_variant ge fs)

/-- The place is in a variant of an enum. -/
def Mem.in_variant (m : Mem) (p : Pointer) : Bool :=
  !p.path.isEmpty && (m.base_with plain_reader p).any (through_variant m.ge p.path)

/-! ## Addresses -/

/-- The numeric address of a pointer, if its storage has one. -/
def Mem.address (m : Mem) (p : Pointer) : Option Nat := do
  let start ← (← m.block p.root).address
  let (_, o) ← m.place (m.same_bytes p)
  some (((start : Int) + o) % (2 : Int) ^ 64).toNat

/-- The size and the alignment of a storage. That of a callable is made up. In front of the
value of an `Rc` there are numbers with an alignment of 8. -/
def Mem.extent (m : Mem) (a : Address) : Nat × Nat :=
  match m.block a with
  | none => (0, 1)
  | some b =>
    let l := ((shape_at m.ge b.ty (m.root_value a)).map (·.1)).getD { size := 8, align := 8 }
    (l.size, if b.counts.isSome then max 8 l.align else b.align.getD l.align)

/-- The cell of a `Box` or a `Vec` without bytes. They allocate nothing, so for Rust it is no
storage. (But a callable is always taken for one, as it is known by its value only.) The same
holds for the cell of something that is only an address. -/
def Mem.no_block (m : Mem) (a : Address) : Bool :=
  match a with
  | .StackSlot _ => false
  | .HeapCell _ => (m.block a).any fun b => b.counts.isNone && !(b.ty matches .TyDynFn _ _) && size_of m.ge b.ty == some 0
  | .StaticCell _ => (m.block a).any (·.absent)

/-- Give a storage an address, if it has none. It is a multiple of the alignment and of
no higher power of two, so nobody can rely on more. Storages do not touch, and an
address is never used again. Where `Box` and `Vec` allocate nothing, their pointer is the
alignment as a number. -/
def Mem.with_address (m : Mem) (a : Address) : Mem :=
  match m.block a with
  | none => m
  | some b =>
    if b.address.isSome then m
    else
      let (size, align) := m.extent a
      if m.no_block a then m.set_block a { b with address := some align } else
      let start := round_up m.next_address (2 * align) + align
      { m.set_block a { b with address := some start } with next_address := start + size + 1 }

/-- The pointer that a value is, or stands for. -/
def value_pointer : Val → Option Pointer
  | .VRef _ p | .VPtr p | .VBox p | .VRc p => some p
  | _ => none

/-- A cell for a function, which is never read; it gives the function an address. -/
def Mem.with_function (m : Mem) (v : Val) : Mem :=
  if (m.functions.lookup v).isSome then m
  else { m with
    functions := (v, m.static_cells.size) :: m.functions
    static_cells := m.static_cells.push (.Alive v)
    static_blocks := m.static_blocks.push { ty := .TyUnit, align := some 4 }
    readonly := m.static_cells.size :: m.readonly }

/-- The bytes of a string, as an array. -/
def byte_array (bs : Bytes) : Val := .VTuple (bs.map fun b => .VInt .U8 b.toNat)

/-- A cell for a string literal, which has the type `[u8; N]`. The same literal has only one. -/
def Mem.with_literal (m : Mem) (bs : Bytes) : Mem :=
  if (m.literals.lookup bs).isSome then m
  else { m with
    literals := (bs, m.static_cells.size) :: m.literals
    static_cells := m.static_cells.push (.Alive (byte_array bs))
    static_blocks := m.static_blocks.push { ty := .TyArray (.TyInt .U8) bs.length }
    readonly := m.static_cells.size :: m.readonly }

/-- `value_pointer`, or the cell of a function. -/
def Mem.pointer_of (m : Mem) (v : Val) : Option Pointer :=
  (value_pointer v).orElse fun _ => (m.functions.lookup v).map fun n => { root := .StaticCell n }

/-- A byte of the address of a pointer. -/
def Mem.pointer_byte (m : Mem) : AByte → Option UInt8
  | .Byte b => some b
  | .Uninit => none
  | .Part v i => do
    let p ← m.pointer_of v
    if i < 8 then (number_bytes 8 (← m.address p))[i]?
    else (number_bytes 8 (← p.elems).2)[i - 8]?

/-- There is no reference to a `t`, as it has no values. -/
def Mem.no_reference (m : Mem) (t : Ty) : Bool :=
  (m.voids || t matches .TyNever | .TyTuple _) && no_values m.ge t

/-- The bytes of the pointer `v`, read as a value of type `t`. -/
def Mem.pointer_value (m : Mem) (t : Ty) (v : Val) : Option Val :=
  let to := fun (u : Ty) => (m.pointer_of v).bind fun p =>
    if (u matches .TySlice _ | .TyStr) && p.elems.isNone then none else some (m.retype u p)
  match t, v with
  | .TyRc _, .VBox _ => none
  | .TyRc u, _ => do
    let p ← to u
    match p.root, ← m.place p with
    | .HeapCell _, (_, 0) => some (.VRc p)
    | _, _ => none
  | .TyLib .Vec u, .VVec p n => do
    let (_, o) ← m.place p
    some (.VVec (m.slice_at p.root p.tag u o (← p.elems).2) n)
  | .TyRef _ n u, _ => if m.no_reference u then none else (to u).map (.VRef n)
  | .TyPtr _ u, _ | .TyLib .NonNull u, _ => (to u).map .VPtr
  | .TyBox u, _ => if m.no_reference u then none else (to u).map .VBox
  | .TyFn _ _ _, _ => match value_pointer v with
    | none => some v
    -- Only a call asks whether there is a function.
    | some p =>
      let function : Option Val := match p.root, p.view with
        | .StaticCell n, some ⟨0, _⟩ | .StaticCell n, none => (m.functions.find? (·.2 == n)).map (·.1)
        | _, _ => none
      function.orElse fun _ => (to .TyUnit).map .VPtr
  | _, .VRef _ _ | _, .VPtr _ | _, .VBox _ | _, .VRc _ => none
  | _, v => some v

/-- The pointer to the `n` elements from the target of `v` on, as a value of type `t`. -/
def Mem.slice_value (m : Mem) (t : Ty) (v : Val) (n : Nat) : Option Val := do
  let u ← match t with
    | .TyRef _ _ (.TySlice u) | .TyPtr _ (.TySlice u) | .TyBox (.TySlice u) | .TyLib .NonNull (.TySlice u) => some u
    | .TyRef _ _ .TyStr | .TyPtr _ .TyStr | .TyBox .TyStr | .TyLib .NonNull .TyStr => some (.TyInt .U8)
    | _ => none
  let p ← m.pointer_of v
  let (_, o) ← m.place p
  if !(t matches .TyPtr _ _) && 2 ^ 63 ≤ n * (← size_of m.ge u) then none
  m.pointer_value t (.VPtr (m.slice_at p.root p.tag u o n))

def Mem.reader (m : Mem) : ByteReader :=
  { number := m.pointer_byte, pointer := m.pointer_value, slice := m.slice_value, keep := true }

def Mem.decode (m : Mem) (t : Ty) (bs : List AByte) : Val := m.decode_with m.reader t bs

/-- The bytes of a value of type `t`. -/
def Mem.encode (m : Mem) (t : Ty) (v : Val) : Option (List AByte) := RustLight.encode m.ge (type_fuel m.ge t) t v

/-- The memory with a cell for `v`, if it is a function. -/
def Mem.with_cell (m : Mem) (v : Val) : Mem :=
  match v with
  | .VFunction _ | .VClosure _ _ => m.with_function v
  | _ => m

/-- The storages that the pointers among the bytes lead to, with addresses. -/
def Mem.with_addresses (m : Mem) (bs : List AByte) : Mem :=
  bs.foldl (fun m b => match b with
    | .Part v _ =>
      let m := m.with_cell v
      match m.pointer_of v with
      | some p => m.with_address p.root
      | none => m
    | _ => m) m

/-! ## The target of a pointer -/

/-- What a write of bytes does to a storage: its new value, and the bytes that are no part
of the new value, by their offset. They are all in the `size` bytes from `start` on, which
are the smallest part of the value around those that were written, `depth` steps into the value.
`turned`: an enum in there has another variant now. -/
structure Change where
  value : Val
  start : Nat
  size : Nat
  depth : Nat := 0
  aside : List (Nat × AByte)
  turned : Bool := false

mutual

/-- The enums in two values of the same type have the same variants. -/
def same_variants : Val → Val → Bool
  | .VCtor _ m vs, .VCtor _ n ws => m == n && all_same_variants vs ws
  | .VStruct _ p fs, .VStruct _ q gs => p == q && fields_same_variants fs gs
  | .VTuple vs, .VTuple ws => all_same_variants vs ws
  | .VManual v, .VManual w | .VMaybe v, .VMaybe w | .VRefCell _ v, .VRefCell _ w => same_variants v w
  | .VCtor _ _ _, _ | .VStruct _ _ _, _ | _, .VCtor _ _ _ | _, .VStruct _ _ _ => false
  | _, _ => true

def all_same_variants : List Val → List Val → Bool
  | v :: vs, w :: ws => same_variants v w && all_same_variants vs ws
  | _, _ => true

def fields_same_variants : List (SymId × Val) → List (SymId × Val) → Bool
  | (_, v) :: vs, (_, w) :: ws => same_variants v w && fields_same_variants vs ws
  | _, _ => true

end

/-- The change by a write of the bytes `new` from `o` on. A byte of a pointer in the place
of a number stays one, so that a pointer may be written in pieces. All other bytes stay
what they are, also if the value is now one that does not have them: another variant of an
enum, for example. -/
def Mem.change (m : Mem) (a : Address) (o : Int) (new : List AByte) : Option Change := do
  let v ← m.root_value a
  let b ← m.block a
  if o < 0 then none
  else if new.isEmpty then some { value := v, start := o.toNat, size := 0, aside := [] }
  else
    let x := around m.ge (type_fuel m.ge b.ty) b.ty v o.toNat new.length []
    let bs ← m.encode x.ty x.value
    if x.offset + new.length ≤ bs.length then
      let start := o.toNat - x.offset
      let bs := splice (m.with_padding a start bs) x.offset new
      let part := m.decode_with { m.reader.strict with keep := false } x.ty bs
      let value ← replace_target { root := a, path := x.path, elems := x.elems } v part
      let told := (m.encode x.ty part).getD []
      let aside := (told.zip bs).zipIdx.filterMap fun ((b, c), i) => match b, c with
        | .Uninit, .Uninit => none
        | .Uninit, c => some (start + i, c)
        | _, _ => none
      some { value, start, size := bs.length, depth := x.path.length, aside, turned := !same_variants x.value part }
    else none

/-- What a pointer leads to, holes included. -/
def Mem.peek (m : Mem) (p : Pointer) : Option Val := do
  let v ← project_value p.path (← m.base_with { m.reader with keep := false } p)
  match p.elems with
  | none => some v
  | some (start, n) => elements start n v

/-- The memory without what is known of the bytes between the parts of values, for a
range of a storage, or all of it. -/
def Mem.without_padding (m : Mem) (a : Address) (range : Option (Nat × Nat) := none) : Mem :=
  if m.padding.isEmpty then m
  else { m with padding := m.padding.filter fun ((b, i), _) =>
    b != a || range.any fun (o, n) => i < o || o + n ≤ i }

/-- The ways to `n` bytes from `o` on, if a storage has the value `v`. -/
def Mem.byte_ways (m : Mem) (a : Address) (v : Option Val) (o n : Nat) : List Way :=
  match m.block a with
  | none => []
  | some b => (List.range n).map fun i => (ways_of m.ge (type_fuel m.ge b.ty) b.ty v (o + i) 1).headD []

/-- The borrows after a change of a storage: where an enum has another variant, there are other
parts, but for each byte the same is allowed as before. -/
def Mem.turn_borrows (m : Mem) (a : Address) (c : Change) : Mem :=
  match c.turned, m.borrows.lookup a with
  | true, some (_ :: _) =>
    let ways := (m.byte_ways a (m.root_value a) c.start c.size).zip (m.byte_ways a (some c.value) c.start c.size)
    { m with borrows := m.borrows.map fun (b, bs) =>
        if b = a then (b, bs.map fun x => { x with perms := x.perms.moved c.depth ways }) else (b, bs) }
  | _, _ => m

/-- The memory after a change of a storage. Storage that has ended stays as it is. -/
def Mem.apply (m : Mem) (a : Address) (c : Change) : Mem :=
  if !m.live a then m
  else
    let m := m.turn_borrows a c
    let m := (m.without_padding a (some (c.start, c.size))).set_entry a (value_slot c.value)
    if c.aside.isEmpty then m else { m with padding := c.aside.map (fun (i, b) => ((a, i), b)) ++ m.padding }

/-- The memory with other bytes in a storage. If there is no such place, nothing changes. -/
def Mem.write_bytes (m : Mem) (a : Address) (o : Int) (bs : List AByte) : Mem :=
  match m.change a o bs with
  | none => m
  | some c => m.apply a c

/-- The memory where a new storage of type `t` has got `s`: also what is `Val.loose` in it becomes a
value, with the other bytes aside. -/
def Mem.sorted_out (m : Mem) (a : Address) (t : Ty) (s : SlotState) : Mem :=
  match s with
  | .Alive v =>
    if v.loose then match m.encode t v with
      | some bs => m.write_bytes a 0 bs
      | none => m
    else m
  | _ => m

/-- A value from the target of a pointer, to be used elsewhere: a `MaybeUninit` in it takes all
its bytes along. -/
def Mem.with_all_bytes (m : Mem) (p : Pointer) (v : Val) : Val :=
  let whole := fun (p : Pointer) (v : Val) => (do
    let (t, o) ← m.place p
    let bs ← m.bytes p.root o (← size_of m.ge t)
    some (m.decode t bs)).getD v
  if (p.view.isNone && !m.padding.any (·.1.1 = p.root)) || !v.has_maybe then v
  else match v with
    -- Behind a `dyn Fn` or the like only the value tells what is in it.
    | .VClosure code captures => .VClosure code (captures.map fun (n, x) => (n, whole (p.sub (.NamedField n)) x))
    | _ => whole p v

/-- `RL_Store.replace_root` at the target of a pointer. Nothing is dropped, and the
borrows are not looked at. If there is no such place, nothing changes. -/
def Mem.write (m : Mem) (p : Pointer) (v : Val) : Mem :=
  match p.view, v.loose with
  | none, false => match (m.root_value p.root).bind (replace_target p · v) with
    | some x =>
      let m := if m.padding.isEmpty then m
        else m.without_padding p.root ((m.place p).bind fun (t, o) => (size_of m.ge t).map (o.toNat, ·))
      m.set_entry p.root (value_slot x)
    | none => m
  | _, _ => match m.place p with
    | some (t, o) => match m.encode t v with
      | some bs => m.write_bytes p.root o bs
      | none => m
    | none => m

mutual

/-- The value may be one without bytes. -/
def maybe_empty : Val → Bool
  | .VUnit => true
  | .VTuple vs | .VCtor _ _ vs => maybe_all_empty vs
  | .VStruct _ _ fs | .VClosure _ fs => maybe_fields_empty fs
  | .VManual v | .VMaybe v => maybe_empty v
  | _ => false

def maybe_all_empty : List Val → Bool
  | [] => true
  | v :: vs => maybe_empty v && maybe_all_empty vs

def maybe_fields_empty : List (SymId × Val) → Bool
  | [] => true
  | (_, v) :: fs => maybe_empty v && maybe_fields_empty fs

end

/-- The target of a pointer is a value without bytes. -/
def Mem.empty_target (m : Mem) (p : Pointer) : Bool :=
  (p.view.isSome || p.elems.any (·.2 = 0) || ((m.root_value p.root).bind (project_value p.path)).any maybe_empty) &&
    ((m.place p).bind fun (t, _) => size_of m.ge t) == some 0

/-- What the part `way` of the target of a view covers. -/
def Mem.view_ways (m : Mem) (p : Pointer) (way : Way) : List Way :=
  (do
    let (t, o) ← m.place p
    let b ← m.block p.root
    if o < 0 then none
    else some ((way_bytes m.ge way t o.toNat).flatMap fun (o, n) =>
      ways_of m.ge (type_fuel m.ge b.ty) b.ty (m.root_value p.root) o n)).getD [[]]

/-- What a pointer covers, if anything, as a part of the value at its address. -/
def Mem.ways (m : Mem) (p : Pointer) : List Way :=
  match p.view with
  | some _ => m.view_ways p []
  | none =>
    let way := p.path.map .of
    match p.elems with
    | none => if m.empty_target p then [] else [way]
    | some (start, n) => if n = 0 then [] else [way ++ [.Items start (start + n)]]

/-! ## Why there is no value -/

/-- Why bytes are not a value of type `t`: some were never written, or they are not valid.
A number is no reference, since it leads to nothing. -/
def raw_fault (bs : List AByte) (t : Ty := .TyInfer) : Fault :=
  if bs.any (· matches .Uninit) then .Uninit
  else if (t matches .TyRef _ _ _ | .TyBox _ | .TyRc _ | .TyFn _ _ _) && (bs.take 8).any fun b => match b with
      | .Byte _ => true
      -- the length of a slice
      | .Part _ i => 8 ≤ i
      | .Uninit => false
  then .NoStorage
  else if bs.any fun b => match b with
    | .Part v _ => (value_pointer v).isNone
    | _ => false
  then .Unknown else .Invalid

mutual

/-- What is wrong with the first part of a value that is not intact. -/
def flaw : Val → Option Fault
  | .VTuple vs | .VCtor _ _ vs => flaw_list vs
  | .VStruct _ _ fs | .VClosure _ fs => flaw_fields fs
  | .VRefCell _ v | .VManual v => flaw v
  | .VHole => some .Uninit
  | .VRaw bs => some (raw_fault bs)
  | _ => none

def flaw_list : List Val → Option Fault
  | [] => none
  | v :: vs => (flaw v).orElse fun _ => flaw_list vs

def flaw_fields : List (SymId × Val) → Option Fault
  | [] => none
  | (_, v) :: fs => (flaw v).orElse fun _ => flaw_fields fs

end

/-- What is wrong with a value of type `t` that is not intact. The parts are looked at in the order
in which they are in the memory, as in Miri. -/
def typed_flaw (ge : Genv) : Nat → Ty → Val → Option Fault
  | 0, _, v => flaw v
  | k + 1, t, v => match v with
    -- An enum is not taken apart if its bytes tell no variant.
    | .VRaw bs => some (raw_fault (match shape ge t with
      | some (_, .Variants tag _) => tag.bytes bs
      | _ => bs) t)
    | .VTuple _ | .VCtor _ _ _ | .VStruct _ _ _ | .VManual _ => match shape_at ge t (some v), v with
      | some (_, .Items u _), .VTuple vs => vs.findSome? (typed_flaw ge k u)
      | some (_, s), _ => ((s.parts (some v)).mergeSort (·.offset ≤ ·.offset)).findSome? fun p => (field_value v p.member).bind (typed_flaw ge k p.ty)
      | _, _ => flaw v
    | v => flaw v

/-- Why the value `v` of type `t` is none of the variants. -/
def no_variant (ge : Genv) (t : Ty) (v : Val) : Fault := (typed_flaw ge (type_fuel ge t) t v).getD .Unknown

/-- Why the path does not lead to a part of the value. -/
def why_no_part : List Member → Val → Fault
  | [], _ => .Unknown
  | f :: fs, v => match field_value v f, f with
    | some x, _ => why_no_part fs x
    | none, .TupleIdx i => ((flaw v).filter fun _ => v matches .VHole | .VRaw _).getD
      (if (array_length v).any (· ≤ i) then .Bounds else .Invalid)
    | none, _ => ((flaw v).filter fun _ => v matches .VHole | .VRaw _).getD .Invalid

/-- Why nothing can be done with the target of a pointer into a storage that has ended. A
pointer made from a number leads to whatever is there now: nothing. -/
def Mem.gone (m : Mem) (p : Pointer) : Fault :=
  if m.no_block p.root || p.tag == ANY_TAG then .NoStorage else .Dangling

/-- Why there is no whole value at the target of a pointer. -/
def Mem.why (m : Mem) (p : Pointer) : Fault :=
  if m.no_block p.root || !m.live p.root then m.gone p
  else if p.tag == ANY_TAG && ((m.place p).any fun (_, o) => o < 0 || o != 0 && (m.extent p.root).1 ≤ o) then .NoStorage
  else match m.base_with { m.reader with keep := false } p with
    | none => match p.view.bind fun w => (size_of m.ge w.ty).map (w.offset, ·) with
      | some (o, n) => if o < 0 || (m.extent p.root).1 < o + n then .Bounds else .Unknown
      | none => .Unknown
    | some v => match project_value p.path v with
      | none => why_no_part p.path v
      | some x => match p.elems with
        | none => (flaw x).getD .Unknown
        | some (start, n) => if x == .VHole then .Uninit else match elements start n x with
          | none => .Bounds
          | some y => (flaw y).getD .Unknown

end RustLight
