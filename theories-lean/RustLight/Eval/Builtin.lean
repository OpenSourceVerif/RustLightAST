import RustLight.Eval.Pattern

/-!
# The standard library

What the functions of `Syntax/Builtins.lean` do. Isabelle does not have this file.

The library itself is written with raw pointers and allocations; here a function
is one action on the memory. For the aliasing rules it makes the accesses that
the code of the library makes.

Where a function moves a pointer or copies memory, it counts in bytes, with the layout
of the type. A pointer that arrives at a part of the right type becomes a path again
(`Mem.pointer_at`).
-/

namespace RustLight

/-! ## Values without content -/

/-- A value of type `t` that has no bytes. -/
def empty_value (ge : Genv) (t : Ty) : Option Val :=
  if size_of ge t = some 0 then some (uninit_of ge t) else none

/-! ## Pointers -/

/-- The target of a reference or a raw pointer. -/
def target (v : Val) : Act Pointer :=
  match v with
  | .VRef _ _ | .VPtr _ | .VAddr .. => follow v
  | _ => stuck

/-- The target of a pointer to a `t` that has a length if `t` is a slice, as an array. -/
def with_length (t : Ty) (length : Option Nat) : Ty :=
  match t, length with
  | .TySlice u, some n => .TyArray u n
  | .TyStr, some n => .TyArray (.TyInt .U8) n
  | _, _ => t

/-- A pointer that was made from a number may have got into a storage in the meantime. -/
def resolved (t : Ty) (v : Val) : Act Val :=
  match v with
  | .VAddr n length true => from_exposed t n length
  | v => return v

/-- The target of a pointer to a `t`. A value without bytes is at every address. Where there is no
storage, this is a place where nothing is. -/
def target_of (t : Ty) (v : Val) : Act Pointer := do
  match ← resolved t v with
  | .VAddr n length exposed => do
    let t := with_length t length
    let ge ← look (·.ge)
    let align := ((layout ge t).map (·.align)).getD 1
    let cell ← match empty_value ge t with
      | some x => alloc_static t x true (some n)
      | none => alloc_absent t n
    return { root := .StaticCell cell, elems := length.map (0, ·), tag := if exposed then ANY_TAG else 0, misaligned := n % align != 0 }
  | v => target v

/-- The number of bytes of `n` values of type `t`. -/
def bytes_of (t : Ty) (n : Int) : Act Int := do
  return n * (← require_v (← look fun m => size_of m.ge t))

/-- The pointer to a `t` that is `d` bytes further. With `inbounds` it must stay in the
storage, or right behind it; otherwise the address is a number modulo `2 ^ 64`. -/
def move_pointer (t : Ty) (inbounds : Bool) (p : Pointer) (d : Int) : Act Val := do
  let (_, o) ← require_v (← look (·.place p))
  if !inbounds && p.tag = ANY_TAG then return ← from_exposed t (((← address_number p) + d) % 2 ^ 64).toNat
  if inbounds then
    if !(← look (·.live p.root)) then stuck (← look (·.gone p))
    let (size, _) ← look (·.extent p.root)
    if o < 0 || size < o || o + d < 0 || size < o + d then
      -- From a number: at an end of the storage it may be a pointer to nothing, if it moves away.
      stuck (if p.tag = ANY_TAG && (o = 0 && d < 0 || o = size && size != 0 && 0 < d) then .NoStorage else .Bounds)
  return .VPtr (← look (·.pointer_at p.root p.tag t ((o + d).bmod (2 ^ 64))))

/-- The element `k` further of the same array, if the pointer is to an element of type
`t` of an array. -/
def Mem.neighbour (m : Mem) (t : Ty) (p : Pointer) (k : Int) : Option Pointer := do
  let .TupleIdx i ← p.path.getLast? | none
  if p.view.isSome || p.elems.isSome || !m.live p.root then none
  let outer := { p with path := p.path.dropLast }
  match ← m.place outer with
  | (.TyArray u n, _) =>
    if same_ty t u && 0 ≤ i + k && i + k < n then some { p with path := outer.path ++ [.TupleIdx (i + k).toNat] } else none
  | _ => none

/-- The pointer `k` elements of type `t` further. -/
def offset_pointer (t : Ty) (inbounds : Bool) (v : Val) (k : Int) : Act Val := do
  if k = 0 then return v
  match v with
  | .VPtr p => do
    match ← look (·.neighbour t p k) with
    | some q => return .VPtr q
    | none => do
      let d ← bytes_of t k
      if d = 0 then return v else move_pointer t inbounds p d
  | .VAddr n _ exposed => do
    let d ← bytes_of t k
    if d = 0 then return v
    else if inbounds then stuck .NoStorage
    else resolved t (.VAddr ((n + d) % 2 ^ 64).toNat none exposed)
  | _ => stuck

/-- The bytes between two pointers into the same storage. Two that have the same address may be
of any storage, or of none. -/
def distance (p q : Val) : Act Int := do
  let number := fun (v : Val) => match v with
    | .VAddr n .. => pure n
    | .VPtr p => address_number p
    | _ => stuck
  match p, q with
  | .VPtr p, .VPtr q => do
    if p.root != q.root then
      if (← number (.VPtr p)) = (← number (.VPtr q)) then return 0 else stuck .Bounds
    let (_, i) ← require_v (← look (·.place p))
    let (_, j) ← require_v (← look (·.place q))
    let (size, _) ← look (·.extent p.root)
    if i = j then return 0
    else if !(← look (·.live p.root)) then stuck (← look (·.gone p))
    else if i < 0 || j < 0 || size < i || size < j then stuck .Bounds
    else return i - j
  | _, _ => if (← number p) = (← number q) then return 0 else stuck .Bounds

/-- The place of `n` elements of type `t` from a pointer to the first one on. -/
def slice_at (t : Ty) (v : Val) (n : Nat) : Act Pointer := do
  match v with
  | .VPtr p => do
    let (_, o) ← require_v (← look (·.place p))
    mark_aligned (← look (·.slice_at p.root p.tag t o n))
  | .VAddr k _ exposed => target_of (.TySlice t) (.VAddr k (some n) exposed)
  | _ => stuck

/-- The array that the reference `v` to a slice or an array leads to, with the
first element and the number of elements. -/
def slice_of (v : Val) : Act (Pointer × Nat × Nat) := do array_at (← target v)

def element (p : Pointer) (i : Nat) : Pointer := p.sub (.TupleIdx i)

/-- `*const T` to the first element of a slice. -/
def first_element (t : Ty) (v : Val) : Act Val := do
  match ← look (·.raw t (← target v)) with
  | .VPtr p => return .VPtr (← look (·.retype t p))
  | .VAddr n _ exposed => return .VAddr n none exposed
  | _ => stuck

/-- The elements `i ..< i + n` of a slice, as a reference. -/
def sub_slice (ge : Genv) (m : Mut) (t : Ty) (v : Val) (i n : Nat) : Act Val := do
  let (p, start, _) ← slice_of v
  make_ref ge m (.TySlice t) { p with elems := some (start + i, n) }

/-- There must be a value of type `t` at a place that is dropped through a pointer. (Of a
variable it is known whether it has one.) -/
def needs_value (d : Dropper) (t : Ty) (p : Pointer) : Act Unit := do
  match flaw (← peek_place p) with
  | none => pure ()
  | some why => do
    let ge ← look (·.ge)
    if type_needs_drop ge (fun c => (d.user c).isSome) (type_fuel ge t) t then stuck why

/-- An assignment through a pointer may be done: what was there is dropped. -/
def may_assign (d : Dropper) (t : Ty) (p : Pointer) : Act Unit := do
  if ← may_write p then do
    open_hole p
    needs_value d t p
  else stuck .ReadOnly

/-! ## Copies of memory -/

/-- Write bytes to a place. -/
def store_bytes (p : Pointer) (bs : List AByte) : Act Unit := do
  let (_, o) ← require_v (← look (·.place p)) .Bounds
  if !(← may_write p) then stuck .ReadOnly
  modify_mem (·.with_addresses bs)
  open_holes p
  match ← look (·.change p.root o bs) with
  | some c => do
    access .Write p
    modify_mem (·.apply p.root c)
  | none => stuck (← look (·.why p))

/-- The target of a pointer is in its storage. -/
def check_inside (p : Pointer) : Act Unit := do
  let (t, o) ← require_v (← look (·.place p)) .Bounds
  let n ← require_v (← look fun m => size_of m.ge t)
  if !(← look (·.live p.root)) || o < 0 || (← look (·.extent p.root)).1 < o + n then stuck (← look (·.why p))

/-- The values at two places have all their bytes: none is kept aside, and the places are of
the type of the values. Then they can be copied instead of the bytes. -/
def Mem.tells_all (m : Mem) (p q : Pointer) : Bool := p.view.isNone && q.view.isNone && m.padding.isEmpty

/-- What a copy of `size` bytes from `p` to `q` needs, in the order of Miri. -/
def check_copy (size : Int) (p q : Pointer) (may_overlap : Bool) : Act Unit := do
  if p.misaligned || q.misaligned then stuck .Align
  check_inside p
  check_inside q
  if !may_overlap && p.root == q.root then
    let (_, i) ← require_v (← look (·.place p))
    let (_, j) ← require_v (← look (·.place q))
    if i < j + size && j < i + size then stuck .Contract

/-- An address without storage that is not a multiple of the alignment of `t`. -/
def Mem.odd_address (m : Mem) (t : Ty) : Val → Bool
  | .VAddr n .. => (layout m.ge t).any (n % ·.align != 0)
  | _ => false

/-- The address of the pointer `v` to a `t` is not a multiple of the alignment. -/
def misaligned_pointer (t : Ty) (v : Val) : Act Bool := do
  match v with
  | .VPtr p => return (← mark_aligned p).misaligned
  | _ => look (·.odd_address t v)

/-- `ptr::copy` of `n` values of type `t`. All is read before anything is written.
Elements of arrays of the type are copied as values, anything else as bytes. -/
def copy_elements (t : Ty) (src dst : Val) (n : Nat) (may_overlap : Bool) : Act Unit := do
  let size ← bytes_of t n
  if 2 ^ 63 ≤ size then stuck .Contract
  if (← misaligned_pointer t src) || (← misaligned_pointer t dst) then stuck .Align
  if size = 0 then return ()
  let p ← slice_at t src n
  let q ← slice_at t dst n
  check_copy size p q may_overlap
  if ← look (·.tells_all p q) then write_place q (← read_raw p) else store_bytes q (← load_bytes p)

/-- `ptr::swap`: two places get the bytes of each other. -/
def swap_bytes (p q : Pointer) : Act Unit := do
  if p.misaligned || q.misaligned then stuck .Align
  if ← look (·.tells_all p q) then
    let a ← read_raw p
    let b ← read_raw q
    disown p
    write_place p b
    disown q
    write_place q a
  else
    let a ← load_bytes p
    let b ← load_bytes q
    store_bytes p b
    store_bytes q a

/-- Swap the values of type `t` at two places, not the bytes between their parts. So the references in
them are made anew. -/
def swap_values (t : Ty) (p q : Pointer) : Act Unit := do
  let ge ← look (·.ge)
  let a ← retag ge none t (← read_place p)
  let b ← retag ge none t (← read_place q)
  write_place p b
  write_place q a
  [(p, a), (p, b), (q, a), (q, b)].forM fun (r, v) => check_written ge t r v

/-! ## Vectors -/

/-- What the `Vec` at a place has room for, as a slice, and the number of its elements. -/
def vec_at (p : Pointer) : Act (Pointer × Nat) := do
  match ← read_place p with
  | .VVec q n => return (q, n)
  | _ => stuck

/-- The number of elements that a `Vec` has room for. -/
def Pointer.capacity (p : Pointer) : Nat := (p.elems.map (·.2)).getD 0

/-- A `Vec` of `n` elements in the new cell `h`, which has as many. -/
def full_vec (h n : Nat) : Val := .VVec { root := .HeapCell h, elems := some (0, n) } n

/-- A new `Vec` with room for `n` elements of type `t`. -/
def new_vec (t : Ty) (n : Nat) : Act Val := do
  let x := uninit_of (← look (·.ge)) t
  let h ← alloc_heap (.TyArray t n) (.Alive (.VTuple (List.replicate n x)))
  return .VVec { root := .HeapCell h, elems := some (0, n) } 0

/-- Room for `n` elements of type `t`. A `Vec` that has to grow moves to a new cell. -/
def vec_reserve (t : Ty) (p : Pointer) (n : Nat) : Act Unit := do
  let (q, len) ← vec_at p
  if n ≤ q.capacity then return ()
  let ge ← look (·.ge)
  let least := if size_of ge t = some 1 then 8 else 4
  let capacity := max (max n (2 * q.capacity)) least
  let new := fun (vs : List Val) =>
    alloc_heap (.TyArray t capacity) (.Alive (.VTuple (vs ++ List.replicate (capacity - vs.length) (uninit_of ge t))))
  let h ← match q.from_start, ← peek_place q with
    | true, .VTuple vs => do
      let h ← new vs
      modify_mem (·.copy_padding q.root (.HeapCell h))
      pure h
    | _, _ => do
      let bs ← load_bytes q
      let h ← new []
      modify_mem (·.write_bytes (.HeapCell h) 0 bs)
      pure h
  free_block q
  write_place p (.VVec { root := .HeapCell h, elems := some (0, capacity) } len)

/-! ## The functions -/

def int_arg : Val → Act Int
  | .VInt _ n => return n
  | _ => stuck

def usize (n : Nat) : Val := .VInt .Usize n

/-- `Layout`: a size, an alignment, and the type that it was made for, if there is one. -/
def layout_value (size align : Nat) (t : Option Ty) : Val := .VCtor ⟨[], t.toList⟩ 0 [usize size, usize align]

/-- The type of a block that is allocated as so many bytes. -/
def raw_block (n : Nat) : Ty := .TyArray (.TyLib .MaybeUninit (.TyInt .U8)) n

/-- A new block of the heap, as `*mut u8`; `byte`: what it is filled with. -/
def new_block (size align : Nat) (t : Option Ty) (byte : AByte) : Act Val := do
  if size = 0 then stuck .Contract
  let t := t.getD (raw_block size)
  let a := Address.HeapCell (← alloc_heap t (value_slot (uninit_of (← look (·.ge)) t)) (some align))
  if byte != .Uninit then modify_mem (·.write_bytes a 0 (List.replicate size byte))
  return .VPtr (← look (·.pointer_at a 0 (.TyInt .U8) 0))

/-- The block that a pointer to its beginning leads to, which has to have this size and
this alignment. -/
def block_at (p : Val) (size align : Nat) : Act Pointer := do
  let p ← target (← resolved (.TyInt .U8) p)
  match p.root, ← look (·.place p) with
  | .HeapCell _, some (_, 0) =>
    if (← look (·.live p.root)) && (← look (·.extent p.root)) == (size, align) &&
      !(← look (·.block p.root)).any (·.counts.isSome) then return p else stuck .BadFree
  | _, _ => stuck .BadFree

/-- The type of a block after it got another size. -/
def resized (ge : Genv) (t : Ty) (size : Nat) : Option Ty :=
  match t with
  | .TyArray u _ => match size_of ge u with
    | some n => if n ≠ 0 && size % n = 0 then some (.TyArray u (size / n)) else none
    | none => none
  | _ => none

/-- `realloc`: a new block with the old content. -/
def resize_block (p : Pointer) (old align new : Nat) : Act Val := do
  let .HeapCell h := p.root | stuck .BadFree
  let whole : Pointer := { root := p.root, tag := p.tag }
  let t ← target_type whole
  let bs ← load_bytes whole
  let q ← new_block new align (resized (← look (·.ge)) t new) .Uninit
  free_cell h p.tag
  store_bytes (← slice_at (.TyInt .U8) q (min old new)) (bs.take (min old new))
  return q

def done : Act Val := return .VUnit

/-- What is in a cell, a `MaybeUninit` or a `ManuallyDrop`. -/
def content (p : Pointer) : Pointer := p.sub (.TupleIdx 0)

/-- The value `v` of type `t` as one of type `u` with the same bytes. -/
def transmute (t u : Ty) (v : Val) : Act Val := do
  if same_ty t u then return v
  let bs ← require_v (← look (·.encode t v))
  modify_mem (·.with_addresses bs)
  settle u (← look (·.decode u bs))

/-- The value of type `t` whose bytes are all zero, but for those that are never data. -/
def zeroed (t : Ty) : Act Val := do
  let n ← bytes_of t 1
  look fun m => m.decode t ((mark_data m.ge (type_fuel m.ge t) t 0 (List.replicate n.toNat false)).map fun known =>
    if known then .Byte 0 else .Uninit)

/-- Raw pointers; `other` if it is another function. The type argument of the call is
`t`. -/
def pointer_call (d : Dropper) (t : Ty) (f : Builtin) (vs : List Val) (other : Act Val) : Act Val :=
  match f, vs with
  | .PtrNull, [] | .PtrNullMut, [] => return .VAddr 0
  | .PtrIsNull, [.VPtr p] => do
    -- A pointer into its storage is not null.
    match p.view with
    | some w => if w.offset < 0 then return .VBool ((← address_number p) = 0) else return .VBool false
    | none => return .VBool false
  | .PtrIsNull, [p] => return .VBool (p matches .VAddr 0 ..)
  | .PtrAdd, [p, n] => do offset_pointer t true p (← int_arg n)
  | .PtrSub, [p, n] => do offset_pointer t true p (-(← int_arg n))
  | .PtrOffset, [p, n] => do offset_pointer t true p (← int_arg n)
  | .PtrWrappingAdd, [p, n] => do offset_pointer t false p (← int_arg n)
  | .PtrWrappingSub, [p, n] => do offset_pointer t false p (-(← int_arg n))
  | .PtrOffsetFrom, [p, q] => do
    let d ← distance p q
    let size ← bytes_of t 1
    if size = 0 || d % size ≠ 0 then stuck .Contract else return .VInt .Isize (d / size)
  | .PtrRead, [p] => do read_place (← target_of t p)
  | .PtrReadUnaligned, [p] => do read_place { ← target_of t p with misaligned := false }
  | .PtrWrite, [p, v] => do
    let q ← target_of t p
    disown q
    write_place q v
    check_written (← look (·.ge)) t q v
    done
  | .PtrWriteUnaligned, [p, v] => do
    let q := { ← target_of t p with misaligned := false }
    disown q
    write_place q v
    check_written (← look (·.ge)) t q v
    done
  | .PtrWriteBytes, [p, b, n] => do
    let n ← index_value n
    let b ← int_arg b
    let size ← bytes_of t n
    if size = 0 then done
    else if 2 ^ 63 ≤ size then stuck .Contract
    else do
      let q ← slice_at t p n
      if q.misaligned then stuck .Align
      if !(← may_write q) then stuck .ReadOnly
      check_inside q
      store_bytes q (List.replicate size.toNat (.Byte b.toNat.toUInt8))
      done
  | .PtrReplace, [p, v] | .MemReplace, [p, v] => do
    let q ← target_of t p
    let old ← read_place q
    write_place q v
    check_written (← look (·.ge)) t q v
    return old
  | .PtrSwap, [p, q] => do
    swap_bytes (← target_of t p) (← target_of t q)
    done
  | .MemSwap, [p, q] => do
    swap_values t (← target_of t p) (← target_of t q)
    done
  | .PtrSwapNonoverlapping, [p, q, n] => do
    let n ← index_value n
    let size ← bytes_of t n
    if (← misaligned_pointer t p) || (← misaligned_pointer t q) || 2 ^ 63 ≤ size then stuck .Contract
    if size = 0 then done
    else if p matches .VAddr 0 .. || q matches .VAddr 0 .. then stuck .Contract
    else do
      let bs ← load_bytes (← slice_at t p n)
      copy_elements t q p n false
      store_bytes (← slice_at t q n) bs
      done
  | .PtrCopy, [p, q, n] => do
    copy_elements t p q (← index_value n) true
    done
  | .PtrCopyNonoverlapping, [p, q, n] => do
    copy_elements t p q (← index_value n) false
    done
  | .PtrDropInPlace, [p] => do
    let q ← target_of t p
    d.lend q fun q => do
      needs_value d t q
      drop_place d q
    done
  -- Numbers
  | .PtrAddr, [p] => do
    match p with
    | .VAddr n .. => return usize n
    | p => return usize (← address_number (← require_v (value_pointer p)))
  | .PtrWithAddr, [p, n] => do
    let n ← index_value n
    match p with
    | .VPtr p => do
      if p.tag = ANY_TAG then return ← from_exposed t n
      let start ← address_number { root := p.root }
      return .VPtr (← look (·.pointer_at p.root p.tag t (n - start)))
    | .VAddr _ _ exposed => resolved t (.VAddr n none exposed)
    | _ => return .VAddr n
  | .PtrWithoutProvenance, [n] => do return .VAddr (← index_value n)
  -- Slices
  | .PtrSliceFrom, [p, n] => do
    let n ← index_value n
    match p with
    | .VPtr q => do
      let (_, o) ← require_v (← look (·.place q))
      return .VPtr (← look (·.slice_at q.root q.tag t o n))
    | .VAddr k _ exposed => return .VAddr k (some n) exposed
    | _ => stuck
  | .PtrSliceLen, [.VAddr _ (some n) _] => return usize n
  | .PtrSliceLen, [.VPtr p] => do
    match p.elems with
    | some (_, n) => return usize n
    | none => match ← look (·.place p) with
      | some (.TyArray _ n, _) => return usize n
      | _ => stuck
  | _, _ => other

/-- `NonNull` and `Box`. -/
def box_call (ge : Genv) (t : Ty) (f : Builtin) (vs : List Val) (other : Act Val) : Act Val :=
  match f, vs with
  | .NonNullNew, [p] => if p matches .VAddr 0 .. then stuck .Invalid else return p
  | .NonNullAsPtr, [p] => return p
  | .NonNullFrom, [p] | .NonNullFromRef, [p] => do
    let p ← target p
    look (·.raw t p)
  | .NonNullDangling, [] => do return .VAddr (← require_v ((layout ge t).map (·.align)))
  | .NonNullAsRef, [p] => do make_ref ge .Shared t (← target_of t (← read_place (← target p)))
  | .NonNullAsMut, [p] => do make_ref ge .Mut t (← target_of t (← read_place (← target p)))
  | .BoxIntoRaw, [.VBox p] => look (·.raw t p)
  | .BoxFromRaw, [.VPtr p] => do
    let length := p.elems.map (·.2)
    -- A value without bytes may be anywhere.
    match empty_value ge (with_length t length) with
    | some x => return .VBox { root := .HeapCell (← alloc_heap (with_length t length) (value_slot x)), elems := length.map (0, ·) }
    | none => return .VBox p
  | .BoxFromRaw, [.VAddr n length exposed] =>
    match empty_value ge (with_length t length) with
    | some x =>
      if n = 0 then stuck .Invalid
      else do return .VBox { root := .HeapCell (← alloc_heap (with_length t length) (value_slot x)), elems := length.map (0, ·) }
    | none => do
      let .VPtr p ← resolved t (.VAddr n length exposed) | stuck .NoStorage
      return .VBox p
  | .BoxLeak, [.VBox p] => make_ref ge .Mut t p
  | _, _ => other

/-- The size and the alignment of what a reference to a `t` leads to. -/
def extent_of (ge : Genv) (t : Ty) (v : Val) : Act Layout := do
  match t, v with
  | .TySlice u, _ => do
    let l ← require_v (layout ge u)
    return { l with size := (← slice_of v).2.2 * l.size }
  | .TyStr, _ => do return { size := (← slice_of v).2.2 }
  | .TyDynFn _ _, _ => do
    let x ← peek_place (← target v)
    require_v ((shape_at ge t (some x)).map (·.1))
  | _, _ => require_v (layout ge t)

/-- Slices and `std::mem`. -/
def slice_call (ge : Genv) (d : Dropper) (ts : List Ty) (t : Ty) (f : Builtin) (vs : List Val) (other : Act Val) : Act Val :=
  match f, vs with
  -- `[T]` and `str`
  | .Len, [v] => do return usize (← slice_of v).2.2
  | .IsEmpty, [v] => do return .VBool ((← slice_of v).2.2 == 0)
  | .SliceAsPtr, [v] | .SliceAsMutPtr, [v] => first_element t v
  | .SliceSwap, [v, i, j] => do
    let (p, start, n) ← slice_of v
    let i ← index_value i
    let j ← index_value j
    if n ≤ i then emit (.ResPanic (.IndexOutOfBounds i n))
    else if n ≤ j then emit (.ResPanic (.IndexOutOfBounds j n))
    else do
      swap_bytes (element p (start + i)) (element p (start + j))
      done
  | .SplitAt, [v, mid] | .SplitAtMut, [v, mid] => do
    let mid ← index_value mid
    let (_, _, n) ← slice_of v
    let m := if f == .SplitAt then Mut.Shared else .Mut
    if n < mid then emit (.ResPanic .SplitOutOfBounds)
    else return .VTuple [← sub_slice ge m t v 0 mid, ← sub_slice ge m t v mid (n - mid)]
  | .SliceFromRaw, [p, n] => do make_ref ge .Shared (.TySlice t) (← slice_at t p (← index_value n))
  | .SliceFromRawMut, [p, n] => do make_ref ge .Mut (.TySlice t) (← slice_at t p (← index_value n))
  -- `std::mem`
  | .MemForget, [_] => done
  | .MemTransmute, [v] => transmute t (ts.getD 1 .TyUnit) v
  | .MemTransmuteCopy, [r] => do
    let u := ts.getD 1 .TyUnit
    let p ← target r
    if (← bytes_of t 1) < (← bytes_of u 1) then emit (.ResPanic (.Message (bytes_of_string
      "cannot transmute_copy if Dst is larger than Src")))
    else read_place (← look (·.retype u p))
  | .MemZeroed, [] => do settle t (← zeroed t)
  | .VariantOf, [r] => do
    let v ← peek_place (← target r)
    let names : List SymId := match t with
      | .TyAdt p _ => match p.resolved_path.bind (ge.adt_table.lookup ·) with
        | some (.IEnum _ _ _ _ _ vs) => vs.map (·.1)
        | _ => []
      | _ => []
    if names.isEmpty then return .VInt .Isize 0
    else match variant_name v with
      | some n => return .VInt .Isize (names.idxOf n)
      | none => stuck (no_variant ge t v)
  | .SizeOf, [] => do return usize (← require_v (layout ge t)).size
  | .AlignOf, [] => do return usize (← require_v (layout ge t)).align
  | .SizeOfVal, [v] => do return usize (← extent_of ge t v).size
  | .AlignOfVal, [v] => do return usize (← extent_of ge t v).align
  | .IsCopy, [] => return .VBool (builtin_copy ge t)
  | .NeedsDrop, [] => return .VBool (type_needs_drop ge (fun c => (d.user c).isSome) (type_fuel ge t) t)
  | .UnreachableUnchecked, [] => stuck .Contract
  | .PanicStr, [v] => do
    let (p, start, n) ← slice_of v
    let bytes ← (List.range n).mapM fun i => do int_arg (← read_place (element p (start + i)))
    emit (.ResPanic (.Message (bytes.map fun b => UInt8.ofNat b.toNat)))
  | _, _ => other

/-- Integers. -/
def integer_call (f : Builtin) (vs : List Val) (other : Act Val) : Act Val :=
  let bits := fun (t : IntTy) (n : Int) => (n % 2 ^ width t).toNat
  let count := fun (n : Nat) => (return .VInt .U32 n : Act Val)
  match f, vs with
  | .WrappingAdd, [.VInt t a, .VInt _ b] => return .VInt t (cast_int t (a + b))
  | .WrappingSub, [.VInt t a, .VInt _ b] => return .VInt t (cast_int t (a - b))
  | .WrappingMul, [.VInt t a, .VInt _ b] => return .VInt t (cast_int t (a * b))
  | .AddOverflows, [.VInt t a, .VInt _ b] => return .VBool !in_range t (a + b)
  | .SubOverflows, [.VInt t a, .VInt _ b] => return .VBool !in_range t (a - b)
  | .MulOverflows, [.VInt t a, .VInt _ b] => return .VBool !in_range t (a * b)
  | .SwapBytes, [.VInt t a] => return .VInt t (cast_int t (bytes_number (number_bytes (width t / 8) a).reverse))
  | .RotateLeft, [.VInt t a, .VInt _ n] =>
    let k := (n % width t).toNat
    return .VInt t (cast_int t (bits t a <<< k ||| bits t a >>> (width t - k)))
  | .CountOnes, [.VInt t a] => count ((List.range (width t)).countP (bits t a).testBit)
  | .LeadingZeros, [.VInt t a] => count (((List.range (width t)).reverse.takeWhile fun i => !(bits t a).testBit i).length)
  | .TrailingZeros, [.VInt t a] => count (((List.range (width t)).takeWhile fun i => !(bits t a).testBit i).length)
  | _, _ => other

/-- Cells, and what is not dropped. -/
def cell_call (ge : Genv) (d : Dropper) (t : Ty) (f : Builtin) (vs : List Val) (other : Act Val) : Act Val :=
  match f, vs with
  -- `Cell<T>` and `UnsafeCell<T>`
  | .CellNew, [v] | .UnsafeCellNew, [v] => return .VTuple [v]
  | .CellGet, [c] => do read_place (content (← target c))
  | .CellSet, [c, v] => do
    let p := content (← target c)
    let old ← read_place p
    write_argument ge t p v
    discard d old
    done
  | .CellReplace, [c, v] => do
    let p := content (← target c)
    let old ← read_place p
    write_argument ge t p v
    return old
  | .CellSwap, [a, b] => do
    let p := content (← target a)
    let q := content (← target b)
    if p.root == q.root then
      let (_, i) ← require_v (← look (·.place p))
      let (_, j) ← require_v (← look (·.place q))
      if i = j then return .VUnit
      if (i - j).natAbs < (← bytes_of t 1) then
        emit (.ResPanic (.Message (bytes_of_string "`Cell::swap` on overlapping non-identical `Cell`s")))
    swap_values t p q
    done
  | .CellIntoInner, [.VTuple [v]] | .UnsafeCellIntoInner, [.VTuple [v]] => return v
  | .CellGetMut, [c] | .UnsafeCellGetMut, [c] => do make_ref ge .Mut t (content (← target c))
  | .CellAsPtr, [c] | .UnsafeCellGet, [c] => do
    let p ← target c
    look (·.raw t (content p))
  -- `RefCell<T>`
  | .RefCellNew, [v] => return .VRefCell 0 v
  | .RefCellState, [c] => do read_place (content (← target c))
  | .RefCellBorrow, [c] => do
    let p ← target c
    let state ← int_arg (← read_place (content p))
    if state < 0 then emit (.ResPanic .AlreadyMutBorrowed)
    else do
      write_place (content p) (.VInt .Isize (state + 1))
      return .VGuard .Shared (p.sub (.TupleIdx 1)) (content p)
  | .RefCellBorrowMut, [c] => do
    let p ← target c
    let state ← int_arg (← read_place (content p))
    if state != 0 then emit (.ResPanic .AlreadyBorrowed)
    else do
      write_place (content p) (.VInt .Isize (-1))
      return .VGuard .Mut (p.sub (.TupleIdx 1)) (content p)
  | .RefParts, [g] | .RefMutParts, [g] => do
    match ← read_place (← target g) with
    | .VGuard _ p c => return .VTuple [← look (·.raw t p), ← look (·.raw (.TyInt .Isize) c)]
    | _ => stuck
  | .RefFrom, [p, c] => return .VGuard .Shared (← target p) (← target c)
  | .RefMutFrom, [p, c] => return .VGuard .Mut (← target p) (← target c)
  | .RefCellIntoInner, [.VRefCell _ v] => return v
  | .RefCellAsPtr, [c] => do
    let p ← target c
    look (·.raw t (p.sub (.TupleIdx 1)))
  | .RefCellGetMut, [c] => do make_ref ge .Mut t ((← target c).sub (.TupleIdx 1))
  -- `MaybeUninit<T>`
  | .UninitNew, [v] => return .VMaybe v
  | .UninitUninit, [] => return .VMaybe (uninit_of ge t)
  | .UninitZeroed, [] => zeroed (.TyLib .MaybeUninit t)
  | .UninitWrite, [r, v] => do
    let p := content (← target r)
    write_argument ge t p v
    make_ref ge .Mut t p
  | .UninitAsPtr, [r] | .UninitAsMutPtr, [r] => do
    let p ← target r
    look (·.raw t (content p))
  | .UninitAssumeInit, [.VMaybe v] => settle t v
  | .UninitAssumeInitRef, [r] => do make_ref ge .Shared t (content (← target r))
  | .UninitAssumeInitMut, [r] => do make_ref ge .Mut t (content (← target r))
  -- `ManuallyDrop<T>`
  | .ManuallyDropNew, [v] => return .VManual v
  | .ManuallyDropIntoInner, [.VManual v] => return v
  | .ManuallyDropDrop, [r] => do
    drop_place d (content (← target r))
    done
  | .ManuallyDropTake, [r] => do read_place (content (← target r))
  | _, _ => other

/-- Blocks of the heap and their owners. -/
def owner_call (ge : Genv) (t : Ty) (f : Builtin) (vs : List Val) (other : Act Val) : Act Val :=
  match f, vs with
  -- `std::alloc`
  | .LayoutNew, [] => do
    let l ← require_v (layout ge t)
    return layout_value l.size l.align t
  | .LayoutArray, [n] => do
    let n ← index_value n
    let l ← require_v (layout ge t)
    return layout_value (n * l.size) l.align (some (.TyArray t n))
  | .LayoutFrom, [n, align] => do
    let align ← index_value align
    if align.isPowerOfTwo && round_up (← index_value n) align < 2 ^ 63 then return layout_value (← index_value n) align none
    else stuck .Contract
  | .LayoutSize, [r] | .LayoutAlign, [r] => do
    match ← read_place (← target r) with
    | .VCtor _ _ [size, align] => return if f == .LayoutSize then size else align
    | _ => stuck
  | .Alloc, [.VCtor c _ [n, align]] => do new_block (← index_value n) (← index_value align) c.args.head? .Uninit
  | .AllocZeroed, [.VCtor c _ [n, align]] => do new_block (← index_value n) (← index_value align) c.args.head? (.Byte 0)
  | .Realloc, [p, .VCtor _ _ [n, align], new] => do
    let old ← index_value n
    let align ← index_value align
    let new ← index_value new
    if !(← look (·.live (← target p).root)) then stuck .Dangling
    if new = 0 then stuck .Contract else resize_block (← block_at p old align) old align new
  | .Dealloc, [p, .VCtor _ _ [n, align]] => do
    let q ← block_at p (← index_value n) (← index_value align)
    match q.root with
    | .HeapCell h => do
      free_cell h q.tag
      done
    | _ => stuck .BadFree
  -- `Rc<T>` and `Weak<T>`
  | .RcStrongCount, [r] | .RcWeakCount, [r] | .WeakStrongCount, [r] => do
    let count := fun h => return usize (← look fun m => if f == .RcWeakCount then (m.counts h).weak - 1 else m.strong_count h)
    match ← read_place (← target r) with
    | .VRc p => do
      let .HeapCell h := p.root | stuck .BadFree
      use_counters p
      count h
    | .VWeak h => count h
    | .VAddr .. => return usize 0
    | _ => stuck
  | .RcPtrEq, [a, b] => do
    match ← read_place (← target a), ← read_place (← target b) with
    | .VRc p, .VRc q => return .VBool (p.root == q.root)
    | v, w => return .VBool (v == w)
  | .RcGetMut, [r] => do make_ref ge .Mut t (← follow (← read_place (← target r)))
  | .RcLeave, [.VRc p] => do
    let .HeapCell h := p.root | stuck .BadFree
    use_counters p
    release_last h p.tag (pure ())
    done
  | .RcCopy, [r] => do
    match ← read_place (← target r) with
    | .VRc p => do
      let h ← copy_cell true (← target_type p) p
      return .VRc { root := .HeapCell h, elems := p.elems.map fun (_, n) => (0, n) }
    | _ => stuck
  | .RcFromPlace, [v] => do
    let p ← target_of t v
    let h ← copy_cell true (← target_type p) p
    return .VRc { root := .HeapCell h, elems := p.elems.map fun (_, n) => (0, n) }
  | .RcAsPtr, [r] => do return .VPtr (← follow (← read_place (← target r)))
  | .RcIntoRaw, [.VRc p] => return .VPtr p
  | .RcFromRaw, [v] => do
    let p ← target v
    match p.root, ← look (·.place p) with
    | .HeapCell _, some (_, 0) =>
      if !(← look (·.live p.root)) then stuck .Dangling
      -- The numbers of the owners would be in front of the block.
      else if (← look (·.block p.root)).any (·.counts.isSome) then return .VRc p else stuck .Bounds
    | _, _ => stuck .BadFree
  | .RcDowngrade, [r] => do
    match ← read_place (← target r) with
    | .VRc p => do
      let .HeapCell h := p.root | stuck .BadFree
      use_counters p
      retain_weak h
      return .VWeak h
    | _ => stuck
  | .WeakNew, [] => return .VAddr 0
  | .WeakAsPtr, [r] => do
    match ← read_place (← target r) with
    | .VWeak h => return .VPtr (← owner_pointer t h)
    | _ => return .VAddr (2 ^ 64 - 1)
  | .WeakFromRaw, [.VPtr p] => do
    match p.root, ← look (·.place p) with
    | .HeapCell h, some (_, 0) => do
      -- One is for the `Rc`s.
      let c ← look (·.counts h)
      if min c.strong 1 < c.weak then return .VWeak h else stuck .BadFree
    | _, _ => stuck .BadFree
  | .WeakFromRaw, [.VAddr n ..] => if n = 2 ^ 64 - 1 then return .VAddr 0 else stuck .BadFree
  | .WeakUpgrade, [r] => do
    match ← read_place (← target r) with
    | .VWeak h => do retain_rc (← owner_pointer t h) (weak := true)
    | _ => stuck .Dangling
  | _, _ => other

/-- Vectors. The rest of `Vec` is written in Rust. -/
def vec_call (ge : Genv) (d : Dropper) (user : AdtId → Option (Pointer → Act Val)) (t : Ty) (f : Builtin) (vs : List Val) (other : Act Val) : Act Val :=
  match f, vs with
  | .VecNew, [] => new_vec t 0
  | .VecWithCapacity, [n] => do new_vec t (← index_value n)
  -- Whether the block is one that a `Vec<T>` may own is only looked at when it is freed.
  | .VecFromRaw, [p, n, capacity] => do
    let n ← index_value n
    let capacity ← index_value capacity
    if capacity = 0 then new_vec t 0
    else if (empty_value ge t).isSome then do
      let .VVec q _ ← new_vec t n | stuck
      return .VVec q n
    else do
      if capacity < n then stuck .Contract
      let q ← target p
      let (_, o) ← require_v (← look (·.place q))
      return .VVec (← look (·.slice_at q.root q.tag t o capacity)) n
  | .VecFrom, [v] => do
    let vec := fun (xs : List Val) => do
      return full_vec (← alloc_heap (.TyArray t xs.length) (.Alive (.VTuple xs))) xs.length
    match v with
    | .VTuple xs => vec xs
    | v => do
      let (p, start, n) ← slice_of v
      if n != 0 && builtin_copy ge t then
        return full_vec (← copy_cell false (.TyArray t n) { p with elems := some (start, n) }) n
      let xs ← (List.range n).mapM fun i => do
        let q := element p (start + i)
        clone_at user d.fuel q (← read_place q)
      vec xs
  | .VecLen, [r] => do return usize (← vec_at (← target r)).2
  | .VecCapacity, [r] => do
    let (q, _) ← vec_at (← target r)
    return usize (if (empty_value ge t).isSome then 2 ^ 64 - 1 else q.capacity)
  | .VecReserve, [r, n] => do
    let p ← target r
    let (_, len) ← vec_at p
    vec_reserve t p (len + (← index_value n))
    done
  | .VecSetLen, [r, n] => do
    let p ← target r
    let (q, _) ← vec_at p
    let n ← index_value n
    if n ≤ q.capacity then write_place p (.VVec q n)
    -- There is always room for values without bytes.
    else if (empty_value ge t).isSome then do
      let .VVec q' _ ← new_vec t (max n (2 * q.capacity)) | stuck
      free_block q
      write_place p (.VVec q' n)
    else stuck .Contract
    done
  | .VecAsPtr, [r] | .VecAsMutPtr, [r] => do
    let (q, _) ← vec_at (← target r)
    look fun m => m.raw t (m.element_at t q 0)
  | _, _ => other

/-- A call of a function of the library with the type arguments `ts`, but for
`CatchUnwind`, which calls something itself. -/
def eval_builtin (ge : Genv) (d : Dropper) (user : AdtId → Option (Pointer → Act Val)) (f : Builtin) (ts : List Ty)
    (vs : List Val) : Act Val :=
  let t := ts.headD .TyUnit
  pointer_call d t f vs <| box_call ge t f vs <| slice_call ge d ts t f vs <| integer_call f vs <| cell_call ge d t f vs <|
    owner_call ge t f vs <| vec_call ge d user t f vs stuck

end RustLight
