import RustLight.Semantics.Pattern
import RustLight.Surface.Library

/-!
# The standard library

What the functions of `Surface/Library.lean` do. Isabelle does not have this file.

The library itself is written with raw pointers and allocations; here a function
is one action on the memory. For the aliasing rules it makes the accesses that
the code of the library makes.

A pointer to an element of an array may move within the array, up to the place
behind its last element. A pointer to anything else counts as one into an array
of length 1; `elems := some (n, 0)` stands for the place `n` elements behind it.
-/

namespace RustSource
open RustLight (IntTy)

/-! ## Values without content -/

/-- Uninitialised memory of a type: the parts of an array, a tuple or a struct may
be written one by one. -/
def uninit (ge : Genv) : Nat → Ty → Val
  | 0, _ => .VHole
  | k + 1, t => match t with
    | .TyUnit | .TyPhantom _ => .VUnit
    | .TyArray u n => .VTuple (List.replicate n (uninit ge k u))
    | .TyTuple ts => .VTuple (ts.map (uninit ge k))
    | .TyLib .MaybeUninit u | .TyLib .ManuallyDrop u => .VManual (uninit ge k u)
    | .TyAdt p us => match p.resolved_path with
      | none => .VHole
      | some q => match ge.adt_table.lookup q, applied_ctor ge q us with
        | some (.IStruct _ _ _ _ _ _), some (fs, ts, _) =>
          let adt : AdtId := ⟨q, canon_tys us⟩
          match fs with
          | .FNamed gs => .VStruct adt q ((gs.map fun (g : Vis × SymId × Ty) => g.2.1).zip (ts.map (uninit ge k)))
          | _ => .VCtor adt (last_name q) (ts.map (uninit ge k))
        | _, _ => .VHole
    | _ => .VHole

def uninit_of (ge : Genv) (t : Ty) : Val := uninit ge (type_fuel ge t) t

/-! ## Pointers -/

/-- The target of a reference or a raw pointer. -/
def target (v : Val) : Act Pointer :=
  match v with
  | .VRef _ _ | .VPtr _ | .VAddr _ => follow v
  | _ => stuck

/-- The array around the element a pointer leads to, the index of the element and
the length of the array. -/
def array_around (p : Pointer) : Act (Pointer × Nat × Nat) := fun m =>
  let single := match p.elems with
    | some (i, _) => ({ p with elems := none }, i, 1)
    | none => (p, 0, 1)
  match m.root_value p.root, p.path.getLast?, p.elems with
  | none, _, _ => (.ResStuck .Dangling, m)
  | some v, some (.TupleIdx i), none =>
    let base := { p with path := p.path.dropLast }
    match (project_value base.path v).bind array_length with
    | some n => (.ResVal (base, i, n), m)
    | none => (.ResVal single, m)
  | _, _, _ => (.ResVal single, m)

/-- The pointer `k` elements further. With `inbounds` it must stay in the array,
or right behind it. -/
def offset_pointer (inbounds : Bool) (v : Val) (k : Int) : Act Val := do
  match v with
  | .VPtr p =>
    if k = 0 then return v
    else if !(← look (·.live p.root)) then stuck (if inbounds then .Dangling else .Unknown)
    else do
      let (base, i, n) ← array_around p
      let j := i + k
      if inbounds && (j < 0 || n < j) then stuck .Bounds
      else if j < 0 then stuck
      else if base == { p with elems := none } then
        return .VPtr { base with elems := if j = 0 then none else some (j.toNat, 0) }
      else return .VPtr { base with path := base.path ++ [.TupleIdx j.toNat] }
  | .VAddr _ => if k = 0 then return v else if inbounds then stuck .Bounds else stuck
  | _ => stuck

/-- The slice of `n` elements that begins at a pointer. -/
def slice_at (v : Val) (n : Nat) : Act Pointer := do
  match v with
  | .VPtr p => do
    let (base, i, len) ← array_around p
    if len < i + n then stuck .Bounds
    else if base == { p with elems := none } then stuck
    else return { base with elems := some (i, n) }
  | .VAddr k =>
    if n = 0 && k ≠ 0 then return { root := .StaticCell (← alloc_static (.VTuple []) false) } else stuck .NoStorage
  | _ => stuck

/-- The array that the reference `v` to a slice or an array leads to, with the
first element and the number of elements. -/
def slice_of (v : Val) : Act (Pointer × Nat × Nat) := do array_at (← target v)

def element (p : Pointer) (i : Nat) : Pointer := p.sub (.TupleIdx i)

/-- `*const T` to the first element of a slice. A literal gets a cell. -/
def first_element (v : Val) : Act Val := do
  match v with
  | .VStr _ => return .VPtr (element { root := .StaticCell (← alloc_static v false) } 0)
  | _ => do
    let (p, i, _) ← slice_of v
    return .VPtr (element p i)

/-- The elements `i ..< i + n` of a slice, as a reference. -/
def sub_slice (ge : Genv) (m : Mut) (t : Ty) (v : Val) (i n : Nat) : Act Val := do
  match v with
  | .VStr bs => return .VStr ((bs.drop i).take n)
  | _ => do
    let (p, start, _) ← slice_of v
    make_ref ge m (.TySlice t) { p with elems := some (start + i, n) }

/-- The value at a place, which may have holes, for a copy of memory. -/
def read_raw (p : Pointer) : Act Val := do
  let v ← peek_place p
  if p.behind then stuck .Bounds
  else do
    access .Read p
    return v

/-- `ptr::copy`. All is read before anything is written. -/
def copy_elements (src dst : Val) (n : Nat) (may_overlap : Bool) : Act Unit := do
  let at_index := fun (v : Val) (i : Nat) => do target (← offset_pointer true v i)
  let from_places ← (List.range n).mapM (at_index src)
  let to_places ← (List.range n).mapM (at_index dst)
  let plain := fun (p : Pointer) => { p with tag := 0 }
  if !may_overlap && from_places.any fun p => to_places.any fun q => plain p == plain q then stuck .Bounds
  else do
    let vs ← from_places.mapM read_raw
    (to_places.zip vs).forM fun (p, v) => write_place p v

/-! ## Vectors -/

/-- The cell and the number of elements of the `Vec` at a place. -/
def vec_at (p : Pointer) : Act (Nat × Nat) := do
  match ← read_place p with
  | .VVec h n => return (h, n)
  | _ => stuck

/-- A new `Vec` with room for `n` elements. -/
def new_vec (n : Nat) : Act Val := do
  return .VVec (← alloc_heap (.Alive (.VTuple (List.replicate n .VHole)))) 0

/-- Room for `n` elements of type `t`. A `Vec` that has to grow moves to a new cell. -/
def vec_reserve (t : Ty) (p : Pointer) (n : Nat) : Act Unit := do
  let (h, len) ← vec_at p
  let cell : Pointer := { root := .HeapCell h }
  match ← peek_place cell with
  | .VTuple vs =>
    if n ≤ vs.length then return ()
    else do
      let least := match t with
        | .TyBool | .TyInt .U8 | .TyInt .I8 => 8
        | _ => 4
      let capacity := max (max n (2 * vs.length)) least
      let h' ← alloc_heap (.Alive (.VTuple (vs ++ List.replicate (capacity - vs.length) .VHole)))
      free_cell h
      write_place p (.VVec h' len)
  | _ => stuck

/-! ## The functions -/

def int_arg : Val → Act Int
  | .VInt _ n => return n
  | _ => stuck

def usize (n : Nat) : Val := .VInt .Usize n

/-- `Layout`: the shape of the block, and that it is an array. -/
def layout (shape : Val) (array : Bool) : Val := .VTuple [.VManual shape, .VBool array]

def done : Act Val := return .VUnit

/-- What is in a cell, a `MaybeUninit` or a `ManuallyDrop`. -/
def content (p : Pointer) : Pointer := p.sub (.TupleIdx 0)

/-- Raw pointers and `Box`; `other` if it is another function. The type argument of the
call is `t`. -/
def pointer_call (ge : Genv) (d : Dropper) (t : Ty) (f : Builtin) (vs : List Val) (other : Act Val) : Act Val :=
  match f, vs with
  -- `std::ptr`
  | .PtrNull, [] | .PtrNullMut, [] => return .VAddr 0
  | .PtrIsNull, [p] => return .VBool (p == .VAddr 0)
  | .PtrAdd, [p, n] => do offset_pointer true p (← int_arg n)
  | .PtrSub, [p, n] => do offset_pointer true p (-(← int_arg n))
  | .PtrOffset, [p, n] => do offset_pointer true p (← int_arg n)
  | .PtrWrappingAdd, [p, n] => do offset_pointer false p (← int_arg n)
  | .PtrWrappingSub, [p, n] => do offset_pointer false p (-(← int_arg n))
  | .PtrOffsetFrom, [.VPtr p, .VPtr q] => do
    let (a, i, _) ← array_around p
    let (b, j, _) ← array_around q
    if { a with tag := 0 } == { b with tag := 0 } then return .VInt .Isize ((i : Int) - j) else stuck .Bounds
  | .PtrRead, [p] => do reinterpret ge t (← read_place (← target p))
  | .PtrWrite, [p, v] => do
    write_place (← target p) v
    done
  | .PtrReplace, [p, v] | .MemReplace, [p, v] => do
    let q ← target p
    let old ← read_place q
    write_place q v
    return old
  | .PtrSwap, [p, q] | .MemSwap, [p, q] => do
    let p ← target p
    let q ← target q
    let a ← read_raw p
    let b ← read_raw q
    write_place p b
    write_place q a
    done
  | .PtrCopy, [p, q, n] => do
    copy_elements p q (← index_value n) true
    done
  | .PtrCopyNonoverlapping, [p, q, n] => do
    copy_elements p q (← index_value n) false
    done
  | .PtrDropInPlace, [p] => do
    drop_place d (← target p)
    done
  -- `NonNull<T>`
  | .NonNullNew, [p] | .NonNullAsPtr, [p] => return p
  | .NonNullFrom, [p] => do return .VPtr (← target p)
  | .NonNullDangling, [] => return .VAddr 1
  | .NonNullAsRef, [p] => do make_ref ge .Shared t (← target (← read_place (← target p)))
  | .NonNullAsMut, [p] => do make_ref ge .Mut t (← target (← read_place (← target p)))
  -- `Box<T>`
  | .BoxIntoRaw, [.VBox h tag] => return .VPtr { root := .HeapCell h, tag }
  | .BoxFromRaw, [p] => do
    match ← target p with
    | { root := .HeapCell h, path := [], elems := none, tag } => return .VBox h tag
    | _ => stuck .BadFree
  | .BoxLeak, [.VBox h tag] => make_ref ge .Mut t { root := .HeapCell h, tag }
  | _, _ => other

/-- Slices and `std::mem`. -/
def slice_call (ge : Genv) (d : Dropper) (ts : List Ty) (t : Ty) (f : Builtin) (vs : List Val) (other : Act Val) : Act Val :=
  match f, vs with
  -- `[T]` and `str`
  | .Len, [.VStr bs] | .StrLen, [.VStr bs] => return usize bs.length
  | .StrAsBytes, [.VStr bs] => return .VStr bs
  | .Len, [v] => do return usize (← slice_of v).2.2
  | .IsEmpty, [.VStr bs] => return .VBool bs.isEmpty
  | .IsEmpty, [v] => do return .VBool ((← slice_of v).2.2 == 0)
  | .SliceAsPtr, [v] | .SliceAsMutPtr, [v] => first_element v
  | .SliceSwap, [v, i, j] => do
    let (p, start, n) ← slice_of v
    let i ← index_value i
    let j ← index_value j
    if n ≤ i then emit (.ResPanic (.IndexOutOfBounds i n))
    else if n ≤ j then emit (.ResPanic (.IndexOutOfBounds j n))
    else do
      let a ← read_place (element p (start + i))
      let b ← read_place (element p (start + j))
      write_place (element p (start + i)) b
      write_place (element p (start + j)) a
      done
  | .SplitAt, [v, mid] | .SplitAtMut, [v, mid] => do
    let mid ← index_value mid
    let n ← match v with
      | .VStr bs => pure bs.length
      | _ => do pure (← slice_of v).2.2
    let m := if f == .SplitAt then Mut.Shared else .Mut
    if n < mid then emit (.ResPanic .SplitOutOfBounds)
    else return .VTuple [← sub_slice ge m t v 0 mid, ← sub_slice ge m t v mid (n - mid)]
  | .SliceFromRaw, [p, n] => do make_ref ge .Shared (.TySlice t) (← slice_at p (← index_value n))
  | .SliceFromRawMut, [p, n] => do make_ref ge .Mut (.TySlice t) (← slice_at p (← index_value n))
  -- `std::mem`
  | .MemForget, [_] => done
  | .MemTransmute, [v] => reinterpret ge (ts.getD 1 .TyUnit) v
  | .MemDrop, [v] => do
    discard d v
    done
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
    write_place p v
    discard d old
    done
  | .CellReplace, [c, v] => do
    let p := content (← target c)
    let old ← read_place p
    write_place p v
    return old
  | .CellSwap, [a, b] => do
    let p := content (← target a)
    let q := content (← target b)
    let x ← read_place p
    let y ← read_place q
    write_place p y
    write_place q x
    done
  | .CellIntoInner, [.VTuple [v]] | .UnsafeCellIntoInner, [.VTuple [v]] => return v
  | .CellGetMut, [c] | .UnsafeCellGetMut, [c] => do make_ref ge .Mut t (content (← target c))
  | .CellAsPtr, [c] | .UnsafeCellGet, [c] => do return .VPtr (content (← target c))
  -- `RefCell<T>`
  | .RefCellNew, [v] => return .VRefCell 0 v
  | .RefCellState, [c] => do read_place (content (← target c))
  | .RefCellBorrow, [c] => do
    let p ← target c
    let state ← int_arg (← read_place (content p))
    if state < 0 then emit (.ResPanic .AlreadyMutBorrowed)
    else do
      write_place (content p) (.VInt .Isize (state + 1))
      return .VGuard .Shared p
  | .RefCellBorrowMut, [c] => do
    let p ← target c
    let state ← int_arg (← read_place (content p))
    if state < 0 then emit (.ResPanic .AlreadyMutBorrowed)
    else if 0 < state then emit (.ResPanic .AlreadyBorrowed)
    else do
      write_place (content p) (.VInt .Isize (-1))
      return .VGuard .Mut p
  | .RefCellIntoInner, [.VRefCell _ v] => return v
  | .RefCellGetMut, [c] => do make_ref ge .Mut t ((← target c).sub (.TupleIdx 1))
  -- `MaybeUninit<T>`
  | .UninitNew, [v] => return .VManual v
  | .UninitUninit, [] => return .VManual (uninit_of ge t)
  | .UninitWrite, [r, v] => do
    let p := content (← target r)
    write_place p v
    make_ref ge .Mut t p
  | .UninitAsPtr, [r] | .UninitAsMutPtr, [r] => do return .VPtr (content (← target r))
  | .UninitAssumeInit, [.VManual v] => if intact v then return v else stuck .Uninit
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
  | .LayoutNew, [] => return layout (uninit_of ge t) false
  | .LayoutArray, [n] => do return layout (.VTuple (List.replicate (← index_value n) (uninit_of ge t))) true
  | .Alloc, [.VTuple [.VManual shape, .VBool array]] => do
    let p : Pointer := { root := .HeapCell (← alloc_heap (value_slot shape)) }
    return .VPtr (if array then element p 0 else p)
  | .Dealloc, [p, .VTuple [.VManual shape, .VBool array]] => do
    match ← target p with
    | { root := .HeapCell h, path, elems := none, tag } => do
      let some v ← look (·.root_value (.HeapCell h)) | stuck .BadFree
      if path == (if array then [.TupleIdx 0] else []) && (!array || array_length v == array_length shape) then
        free_cell h tag
        done
      else stuck .BadFree
    | _ => stuck .BadFree
  -- `Rc<T>` and `Weak<T>`
  | .RcStrongCount, [r] | .RcWeakCount, [r] | .WeakStrongCount, [r] => do
    match ← read_place (← target r) with
    | .VRc h | .VWeak h => do
      let n ← look fun m => if f == .RcWeakCount then m.rc_weak.count h else m.strong_count h
      return usize n
    | .VAddr _ => return usize 0
    | _ => stuck
  | .RcPtrEq, [a, b] => do return .VBool ((← read_place (← target a)) == (← read_place (← target b)))
  | .RcGetMut, [r] => do make_ref ge .Mut t (← follow (← read_place (← target r)))
  | .RcTake, [.VRc h] => do
    let v ← move_place { root := .HeapCell h }
    free_cell h
    return v
  | .RcAsPtr, [r] => do return .VPtr (← follow (← read_place (← target r)))
  | .RcIntoRaw, [.VRc h] => return .VPtr { root := .HeapCell h }
  | .RcFromRaw, [p] => do
    match ← target p with
    | { root := .HeapCell h, path := [], elems := none, tag := _ } =>
      if ← look (·.live (.HeapCell h)) then return .VRc h else stuck .Dangling
    | _ => stuck .BadFree
  | .RcDowngrade, [r] => do
    match ← read_place (← target r) with
    | .VRc h => do
      modify_mem fun m => { m with rc_weak := h :: m.rc_weak }
      return .VWeak h
    | _ => stuck
  | .WeakNew, [] => return .VAddr 0
  | .WeakUpgrade, [r] => do
    match ← read_place (← target r) with
    | .VWeak h => retain_rc h
    | _ => stuck .Dangling
  | _, _ => other

/-- Vectors. The rest of `Vec` is written in Rust. -/
def vec_call (d : Dropper) (user : AdtId → Option (Pointer → Act Val)) (t : Ty) (f : Builtin) (vs : List Val) (other : Act Val) : Act Val :=
  match f, vs with
  | .VecNew, [] => new_vec 0
  | .VecWithCapacity, [n] => do new_vec (← index_value n)
  | .VecFrom, [v] => do
    let vec := fun (xs : List Val) => do return .VVec (← alloc_heap (.Alive (.VTuple xs))) xs.length
    match v with
    | .VTuple xs => vec xs
    | .VStr bs => vec (bs.map fun b => .VInt .U8 b.toNat)
    | v => do
      let (p, start, n) ← slice_of v
      let xs ← (List.range n).mapM fun i => do
        let q := element p (start + i)
        clone_at user d.fuel q (← read_place q)
      vec xs
  | .VecLen, [r] => do return usize (← vec_at (← target r)).2
  | .VecCapacity, [r] => do
    let (h, _) ← vec_at (← target r)
    return usize (← require_v (array_length (← peek_place { root := .HeapCell h })))
  | .VecReserve, [r, n] => do
    let p ← target r
    let (_, len) ← vec_at p
    vec_reserve t p (len + (← index_value n))
    done
  | .VecSetLen, [r, n] => do
    let p ← target r
    let (h, _) ← vec_at p
    write_place p (.VVec h (← index_value n))
    done
  | .VecAsPtr, [r] | .VecAsMutPtr, [r] => do
    let (h, _) ← vec_at (← target r)
    return .VPtr (element { root := .HeapCell h } 0)
  | _, _ => other

/-- A call of a function of the library with the type arguments `ts`, but for
`CatchUnwind`, which calls something itself. -/
def eval_builtin (ge : Genv) (d : Dropper) (user : AdtId → Option (Pointer → Act Val)) (f : Builtin) (ts : List Ty)
    (vs : List Val) : Act Val :=
  let t := ts.headD .TyUnit
  pointer_call ge d t f vs <| slice_call ge d ts t f vs <| cell_call ge d t f vs <| owner_call ge t f vs <|
    vec_call d user t f vs stuck

end RustSource
