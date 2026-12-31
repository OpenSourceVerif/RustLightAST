import RustLight.Memory.Bytes

/-!
# Accesses

What can be done with the memory, first part: `theories/semantics/memory/RL_Store.thy`. Allocation, reads, writes
and moves, new references. Every access also keeps the aliasing rules (`Memory/TreeBorrows.lean`).

A pointer that sees storage as another type (`Pointer.view`) goes through the bytes, see
`Memory/Bytes.lean`; the operations here do not know the difference.

Not in Isabelle: static cells, the borrows, the reason why something is stuck.
-/

namespace RustLight

/-! ## Actions -/

/-- `RL_Store.action`: a computation on the memory. -/
def Act (α : Type) := Mem → Outcome α × Mem

/-- `RL_Store.emit`. -/
def emit {α : Type} (r : Outcome α) : Act α := fun m => (r, m)

/-- `RL_Store.bind_v`. -/
def bind_v {α β : Type} (a : Act α) (f : α → Act β) : Act β := fun m =>
  match a m with
  | (.ResVal x, m) => f x m
  | (.ResReturn v, m) => (.ResReturn v, m)
  | (.ResBreak l v, m) => (.ResBreak l v, m)
  | (.ResContinue l, m) => (.ResContinue l, m)
  | (.ResPanic r, m) => (.ResPanic r, m)
  | (.ResTimeout, m) => (.ResTimeout, m)
  | (.ResStuck w, m) => (.ResStuck w, m)

instance : Monad Act where
  pure x := emit (.ResVal x)
  bind := bind_v

def stuck {α : Type} (why : Fault := .Unknown) : Act α := emit (.ResStuck why)

/-- `RL_Store.require_v`. -/
def require_v {α : Type} (x : Option α) (why : Fault := .Unknown) : Act α :=
  match x with
  | some a => pure a
  | none => stuck why

def get_mem : Act Mem := fun m => (.ResVal m, m)

/-- Something about the memory. (After `get_mem` the memory is there twice, and the
next change copies it; so this is used where memory changes afterwards.) -/
def look {α : Type} (f : Mem → α) : Act α := fun m => (.ResVal (f m), m)

def set_mem (m : Mem) : Act Unit := fun _ => (.ResVal (), m)

/-- Change the memory. -/
def modify_mem (f : Mem → Mem) : Act Unit := fun m => (.ResVal (), f m)

/-! ## Allocation -/

/-- `RL_Store.alloc_slot`: a new slot for a value of type `t`, at the end of the stack. -/
def alloc_slot (t : Ty) (s : SlotState) : Act Pointer := fun m =>
  let n := m.stack_slots.size
  (.ResVal { root := .StackSlot n }, { m with
    stack_slots := m.stack_slots.push s, slot_blocks := m.slot_blocks.push { ty := t }
    open_slots := n :: m.open_slots }.sorted_out (.StackSlot n) t s)

/-- The slot that the next allocation gets. -/
def next_slot : Act Nat := look (·.stack_slots.size)

/-- `RL_Store.alloc_heap`. `align`: the alignment, if it is not that of the type. -/
def alloc_heap (t : Ty) (s : SlotState) (align : Option Nat := none) : Act Nat := fun m =>
  let h := m.heap_cells.size
  (.ResVal h, { m with
    heap_cells := m.heap_cells.push s, heap_blocks := m.heap_blocks.push { ty := t, align } }.sorted_out (.HeapCell h) t s)

/-- A new cell for the value of an `Rc`. -/
def alloc_counted (t : Ty) (v : Val) : Act Nat := fun m =>
  let h := m.heap_cells.size
  let s := value_slot v
  (.ResVal h, { m with
    heap_cells := m.heap_cells.push s, heap_blocks := m.heap_blocks.push { ty := t, counts := some {} }
    }.sorted_out (.HeapCell h) t s)

/-- A cell for a static or a constant, which never ends. `address`: it is for a value without bytes
that a pointer to this address leads to. -/
def alloc_static (t : Ty) (v : Val) (writable : Bool) (address : Option Nat := none) : Act Nat := fun m =>
  let n := m.static_cells.size
  let s := value_slot v
  (.ResVal n, { m with
    static_cells := m.static_cells.push s
    static_blocks := m.static_blocks.push { ty := t, address, absent := address.isSome }
    readonly := if writable then m.readonly else n :: m.readonly }.sorted_out (.StaticCell n) t s)

/-- A cell for the address `n`, where nothing is. So it can be named as the place of a `t`. -/
def alloc_absent (t : Ty) (n : Nat) : Act Nat := fun m =>
  (.ResVal m.static_cells.size, { m with
    static_cells := m.static_cells.push .Dead
    static_blocks := m.static_blocks.push { ty := t, address := some n, absent := true } })

/-! ## Accesses -/

/-- The call with an argument in this slot has not returned. -/
def Mem.active (m : Mem) (g : Guard) : Bool := g.slot.any fun n => m.live (.StackSlot n)

/-- The tags of the exposed pointers into a storage, the last one first. -/
def Mem.exposed_tags (m : Mem) (a : Address) : List Tag := (m.exposed.filter (·.1 = a)).map (·.2)

/-- The borrows after an access by `p` to these parts of its storage, whose borrows are `bs`. -/
def Mem.access_ways (m : Mem) (a : Access) (p : Pointer) (bs : Borrows) (ways : List Way) : Option Mem :=
  (bs.access_from m.active a (m.exposed_tags p.root) p.tag ways).map fun bs =>
    { m with borrows := m.borrows.map fun x => if x.1 = p.root then (x.1, bs) else x }

/-- The borrows after an access to the target of a pointer. An access to nothing is always
allowed; but where a reference to a part of an enum was used before, there was something, in
another variant. -/
def Mem.access (m : Mem) (a : Access) (p : Pointer) : Option Mem :=
  if !m.aliasing then some m
  else match m.borrows.lookup p.root with
    | none => if p.tag = 0 || p.tag = ANY_TAG || (m.ways p).isEmpty then some m else none
    | some bs =>
      let ways := m.ways p
      if ways.isEmpty then
        if p.view.isNone && (bs.find? (·.tag = p.tag)).any (·.perms.lost (p.path.map .of)) && m.in_variant p then none else some m
      else m.access_ways a p bs ways

/-- The borrows are looked at before the alignment, as in Miri. -/
def access (a : Access) (p : Pointer) : Act Unit := do
  let m ← require_v ((← get_mem).access a p) .Alias
  if p.misaligned then stuck .Align else set_mem m

/-- Why there is no value at the target of a pointer, where all rules for a read are looked
at in the order of Miri: storage and bounds, borrows, alignment, value. -/
def Mem.why_not (m : Mem) (p : Pointer) : Fault :=
  let why := m.why p
  if [.Dangling, .NoStorage, .Bounds].contains why then why
  else if (m.access .Read p).isNone then .Alias
  else if p.misaligned then .Align else why

/-- The memory in which the bytes at a view can be read: a pointer that is read as a
number has to have an address. -/
def Mem.before_view (m : Mem) (p : Pointer) : Mem :=
  match p.view with
  | none => m
  | some w => m.with_addresses (((size_of m.ge w.ty).bind (m.bytes p.root w.offset)).getD [])

/-- `RL_Store.peek_place`. This is not an access. -/
def peek_place (p : Pointer) : Act Val := fun m =>
  let m := m.before_view p
  match m.peek p with
  | some v => (.ResVal v, m)
  | none => (.ResStuck (m.why_not p), m)

/-- The value `v` of type `t`, which must be whole. Bytes of a pointer in the place of a
number are read as its address. -/
def settle (t : Ty) (v : Val) : Act Val := do
  match flaw v with
  | none => return v
  | some why => do
    let bs ← require_v (← look (·.encode t v)) why
    modify_mem (·.with_addresses bs)
    let w ← look (·.decode t bs)
    match flaw w with
    | none => return w
    | some why => stuck ((← look fun m => typed_flaw m.ge (type_fuel m.ge t) t w).getD why)

/-- The type of the target of a pointer, as far as it is known. -/
def Mem.type_at (m : Mem) (p : Pointer) : Ty := ((m.place p).map (·.1)).getD .TyInfer

def target_type (p : Pointer) : Act Ty := look (·.type_at p)

/-- `RL_Store.read_place`: the value at a place, which must be whole. -/
def read_place (p : Pointer) : Act Val := do
  let v ← peek_place p
  access .Read p
  let v ← look (·.with_all_bytes p v)
  if (flaw v).isNone then return v else settle (← target_type p) v

/-- The place is not in a constant or an immutable static, or has no bytes. -/
def may_write (p : Pointer) : Act Bool := look fun m =>
  match p.root with
  | .StaticCell n => !m.readonly.contains n || m.empty_target p
  | _ => true

mutual

/-- The paths to what is missing in a value, not counting what is never dropped. -/
def hole_paths : Val → List (List Member)
  | .VHole => [[]]
  | .VTuple vs | .VCtor _ _ vs => hole_paths_list 0 vs
  | .VStruct _ _ fs | .VClosure _ fs => hole_paths_fields fs
  | .VRefCell _ v => (hole_paths v).map (.TupleIdx 1 :: ·)
  | _ => []

def hole_paths_list : Nat → List Val → List (List Member)
  | _, [] => []
  | i, v :: vs => (hole_paths v).map (.TupleIdx i :: ·) ++ hole_paths_list (i + 1) vs

def hole_paths_fields : List (SymId × Val) → List (List Member)
  | [] => []
  | (n, v) :: fs => (hole_paths v).map (.NamedField n :: ·) ++ hole_paths_fields fs

end

/-- How many steps from the value `v`, which has been reached after `n` steps, lead to something that was moved
out, if the path does. -/
def hole_on_way : Nat → List Member → Val → Option Nat
  | n, _, .VHole => some n
  | _, [], _ => none
  | n, f :: fs, v => (field_value v f).bind (hole_on_way (n + 1) fs)

/-- Storage that a value was moved out of is there and has no value, like storage that was never
written: a raw pointer may write the parts of a struct there one by one. They are not the variable's. -/
def open_hole (p : Pointer) : Act Unit := do
  if p.view.isSome then return
  let some n := (← look (·.root_value p.root)).bind (hole_on_way 0 p.path) | return
  let q := { p with path := p.path.take n, elems := none }
  let v ← look fun m => uninit_of m.ge (m.type_at q)
  if v matches .VHole then return
  modify_mem (·.write q v)
  if p.root matches .StackSlot _ then modify_mem fun m => { m with unowned := (q.root, q.path) :: m.unowned }

/-- The parts of a variable that something was moved out of and that a pointer to other parts covers, too. -/
def Mem.holes_at (m : Mem) (p : Pointer) : List Pointer :=
  if p.view.isNone && p.elems.isNone || !(p.root matches .StackSlot _) then []
  else
    let area := fun (p : Pointer) => (m.place p).bind fun (t, o) => (size_of m.ge t).map fun n => (o, o + n)
    let holes := (((m.root_value p.root).map hole_paths).getD []).map fun path => ({ root := p.root, path } : Pointer)
    holes.filter fun hole => match area p, area hole with
      | some (start, stop), some (i, j) => i < stop && start < j
      | _, _ => false

/-- Before a write to parts that are not a whole part of a variable: `open_hole` for all of them that
something was moved out of. -/
def open_holes (p : Pointer) : Act Unit := do
  (← look (·.holes_at p)).forM fun hole => do
    open_hole hole
    modify_mem fun m => { m with unowned := (hole.root, hole.path) :: m.unowned }

/-- `RL_Store.write_place`. Nothing is dropped. -/
def write_place (p : Pointer) (v : Val) : Act Unit := do
  if !(← may_write p) then stuck .ReadOnly
  else do
    let _ ← peek_place p
    access .Write p
    open_holes p
    -- Where a pointer is written, a number may be read.
    if p.view.isSome then modify_mem (·.with_addresses [.Part v 0])
    modify_mem (·.write p v)

/-- Before a write through a raw pointer: what was moved out of a variable there is not
the variable's again. That the place may be written is looked at before anything else. -/
def disown (p : Pointer) : Act Unit := do
  if !(← may_write p) then stuck .ReadOnly
  open_hole p
  let old ← peek_place p
  match p.root with
  | .StackSlot _ =>
    if intact old || p.view.isSome || p.elems.isSome then pure ()
    else modify_mem fun m =>
      let manual := (List.range p.path.length).any fun n =>
        (m.peek { p with path := p.path.take n }).any (· matches .VManual _ | .VMaybe _)
      if manual then m
      else { m with unowned := (hole_paths old).map (fun path => (p.root, p.path ++ path)) ++ m.unowned }
  | _ => pure ()

/-- Before a variable or a part of it gets a value or ends: what is there and not the
variable's is forgotten. -/
def Mem.forget_unowned (m : Mem) (p : Pointer) : Mem :=
  if m.unowned.isEmpty then m
  else
    let (mine, others) := m.unowned.partition fun (a, path) => a == p.root && p.path.isPrefixOf path
    mine.foldl (fun m (a, path) => m.write { root := a, path } .VHole) { m with unowned := others }

/-- What is written later into a part of a `Box` that was moved out is not the `Box`'s, unless it is assigned
to the part itself. For variables, `disown` says so. -/
def Mem.moved_out (m : Mem) (p : Pointer) : Mem :=
  match p.root with
  | .HeapCell _ => { m with unowned := (p.root, p.path) :: m.unowned }
  | _ => m

/-- `RL_Store.move_place`: the value at a place, which becomes a hole. For the
aliasing rules this is a read. The bytes of a storage of another type stay as they are,
as in Rust. -/
def move_place (p : Pointer) : Act Val := do
  let v ← read_place p
  if p.view.isNone then modify_mem fun m => (m.write p .VHole).moved_out p
  return v

/-- `RL_Store.pointer_place`: what a pointer points to. -/
def pointer_place : Val → Option Pointer
  | .VRef _ p | .VPtr p | .VBox p | .VRc p | .VGuard _ p _ => some p
  | .VVec p n => some (p.take n)
  | _ => none

/-- The pointer leads out of its storage, or the storage has ended. -/
def Mem.outside (m : Mem) (p : Pointer) : Bool :=
  !m.live p.root || (m.place p).any fun (_, o) => o < 0 || (m.extent p.root).1 < o

/-- The place, with the mark `misaligned` if its address is not a multiple of the
alignment of its type. That needs a look only if the pointer was cast, or if there are
packed structs. A value without bytes is at every address, also where there is no storage;
then it gets one. -/
def mark_aligned (p : Pointer) : Act Pointer := do
  if p.view.isNone && !(← look (·.packed)) && (← look (·.live p.root)) then return p
  else match ← look fun m => (m.place p).bind fun (t, _) => (layout m.ge t).map (t, ·) with
    | none => return p
    | some (t, l) => do
      let misaligned ← if l.align = 1 then pure false else do
        modify_mem (·.with_address p.root)
        pure ((← look (·.address p)).any (· % l.align != 0))
      if l.size = 0 && (← look (·.outside p)) then
        let x := uninit_of (← look (·.ge)) t
        modify_mem (·.with_address p.root)
        return { root := .StaticCell (← alloc_static t x true (← look (·.address p))), elems := p.elems.map fun (_, n) => (0, n), misaligned }
      else return { p with misaligned }

/-- The `Box` or `Vec` with this cell is gone, but nothing was allocated for it. So pointers
to it still lead to values, which have no bytes. -/
def Mem.never_there (m : Mem) (a : Address) : Bool := a matches .HeapCell _ && !m.live a && m.no_block a

/-- The place is not at the address 0, which no reference has. -/
def not_null (p : Pointer) : Act Unit := do
  if ← look fun m => (m.block p.root).any (·.absent) && m.address p == some 0 then stuck .NoStorage

/-- The target of a pointer, to go there. -/
def follow (v : Val) : Act Pointer := do
  match v with
  | .VAddr .. => stuck .NoStorage
  | .VPtr p => do
    open_hole p
    mark_aligned p
  | _ => do
    let p ← look (·.same_bytes (← require_v (pointer_place v)))
    if ← look (·.never_there p.root) then mark_aligned p else return p

/-- The target of a new reference is there. It needs no value. -/
def expect_target (p : Pointer) : Act Unit := do
  if (← peek_place p) matches .VHole then open_hole p

/-- The parts of a value of type `t`, each with whether it is frozen behind a
shared reference: all but the content of cells is, also the bytes between the parts of a
struct. An enum or a union with a cell in it counts as one. -/
def frozen_parts (ge : Genv) : Nat → Ty → List (Way × Bool)
  | 0, _ => [([], false)]
  | k + 1, t =>
    let all := fun (parts : List (Step × Ty)) =>
      let parts := parts.flatMap fun (s, u) => (frozen_parts ge k u).map fun (way, frozen) => (s :: way, frozen)
      let padding := match shape ge t with
        | some (l, .Parts ps _) => !(gaps_between l.size ps).isEmpty
        | _ => false
      if padding then parts ++ [([.Field PADDING], true)] else if parts.any (·.2) then parts else [([], false)]
    if !has_cell ge (k + 1) t then [([], true)]
    else match t with
      | .TyTuple ts => all (ts.zipIdx.map fun (u, i) => (.of (.TupleIdx i), u))
      | .TyArray u n => all [(.Items 0 n, u)]
      | .TySlice u => all [(.Items 0 (2 ^ 64), u)]
      | .TyLib .ManuallyDrop u => all [(.of (.TupleIdx 0), u)]
      | .TyLib .RefCell u => all [(.of (.TupleIdx 0), .TyLib .Cell (.TyInt .Isize)), (.of (.TupleIdx 1), .TyLib .UnsafeCell u)]
      | .TyAdt p us => match p.resolved_path.bind fun q => if is_union ge q then none else applied_ctor ge q us with
        | some (fs, ts, _) => all (((field_members fs).map .of).zip ts)
        | none => [([], false)]
      | .TyDynFn (.TyCode u :: _) _ => match ge.code_of u with
        | some (.Closure code) => all ((code.names.map (.of ∘ .NamedField)).zip code.types)
        | _ => [([], false)]
      | _ => [([], false)]

/-- The parts `ps` of the target of `p`, each with whether it is frozen, as parts of its storage. -/
def Mem.ways_to (m : Mem) (p : Pointer) (ps : List (Way × Bool)) : List (Way × Bool) :=
  match p.view with
  | none => (m.ways p).flatMap fun way => ps.map fun (part, frozen) => match p.elems, part with
    -- Which elements they are, the pointer tells.
    | some _, .Items _ _ :: part => (way ++ part, frozen)
    | _, part => (way ++ part, frozen)
  | some _ => ps.flatMap fun (part, frozen) => (m.view_ways p part).map (·, frozen)

/-- A new reference to the target of `p`, made from it. `ps` are the parts of the
target, each with whether it is frozen; `guard`: the reference is an argument of a
call. The target must be there. -/
def reborrow (m : Mut) (guard : Option Guard) (ps : List (Way × Bool)) (p : Pointer) : Act Pointer := do
  if ← look (·.never_there p.root) then return p
  let p ← look (·.same_bytes p)
  not_null p
  expect_target p
  let p ← mark_aligned p
  let s ← get_mem
  -- From a number that is the end of a storage nobody knows which one it is.
  if !s.aliasing || p.tag = ANY_TAG && (s.place p).any fun (_, o) => o = (s.extent p.root).1 then
    if p.misaligned then stuck .Align else return p
  else do
    let old := (s.borrows.lookup p.root).getD []
    let (tag, bs) ← require_v
      (old.reborrow s.active (s.exposed_tags p.root) p.tag s.next_tag m guard (ps.all (·.2)) (s.ways_to p ps)) .Alias
    if p.misaligned then stuck .Align
    let borrows := if s.borrows.any (·.1 == p.root)
      then s.borrows.map fun x => if x.1 = p.root then (x.1, bs) else x
      else (p.root, bs) :: s.borrows
    let guarded := if guard.any s.active && m == .Mut then (p.root, tag) :: s.guarded else s.guarded
    set_mem { s with borrows, guarded, next_tag := s.next_tag + 1 }
    return { p with tag }

/-- A place of type `t` as a raw pointer. A pointer to a part of an enum is one to bytes, as the
enum may get another variant. Where `Box` and `Vec` allocate nothing, there is only a number. -/
def Mem.raw (m : Mem) (t : Ty) (p : Pointer) : Val :=
  let p := m.same_bytes p
  if m.no_block p.root then .VAddr ((m.address p).getD (m.extent p.root).2) (p.elems.map (·.2)) (p.tag = ANY_TAG)
  else if m.in_variant p then match m.place p, p.elems with
    | some (.TyArray u n, o), some _ => .VPtr (m.slice_at p.root p.tag u o n)
    | some (_, o), _ => .VPtr (m.pointer_at p.root p.tag t o)
    | none, _ => .VPtr p
  else .VPtr { p with misaligned := false, variants := [] }

/-! ## Copies of a storage -/

/-- The value at a place, which may have holes. -/
def read_raw (p : Pointer) : Act Val := do
  let v ← peek_place p
  access .Read p
  return v

/-- The bytes that are kept aside for the storage `a` are also those of `b`, as far as `b` goes. -/
def Mem.copy_padding (m : Mem) (a b : Address) : Mem :=
  if m.padding.isEmpty then m
  else
    let size := (m.extent b).1
    let new := m.padding.filterMap fun ((c, i), x) => if c = a && i < size then some ((b, i), x) else none
    { m with padding := new ++ m.padding }

/-- The bytes at a place, with those that are no part of the value. -/
def load_bytes (p : Pointer) : Act (List AByte) := do
  let (t, o) ← require_v (← look (·.place p)) .Bounds
  let n ← require_v (← look fun m => size_of m.ge t)
  match ← look (·.bytes p.root o n) with
  | some bs => do
    access .Read p
    return bs
  | none => stuck (← look (·.why p))

/-- The place is all of a storage, or an array in the beginning of it, with the type of the
storage. -/
def Pointer.from_start (p : Pointer) : Bool :=
  p.view.isNone && p.path.isEmpty && p.elems.all (·.1 = 0)

/-- A new cell of the heap for a `t`, which gets all bytes of the place `p` of the same size.
`counted`: it is for an `Rc`. -/
def copy_cell (counted : Bool) (t : Ty) (p : Pointer) : Act Nat := do
  let new := fun (v : Val) => if counted then alloc_counted t v else alloc_heap t (value_slot v)
  if p.from_start then
    let h ← new (← read_raw p)
    modify_mem (·.copy_padding p.root (.HeapCell h))
    return h
  else
    let bs ← load_bytes p
    let h ← new (uninit_of (← look (·.ge)) t)
    modify_mem (·.write_bytes (.HeapCell h) 0 bs)
    return h

end RustLight
