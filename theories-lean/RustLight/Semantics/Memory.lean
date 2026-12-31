import RustLight.Semantics.Bytes
import Std.Data.HashSet

/-!
# Memory

What can be done with the memory: `theories/semantics/RL_Store.thy` and
`RL_Cleanup.thy`.

The layers are: accesses, which also keep the aliasing rules; clone and drop; the end
of scopes. A pointer that sees storage as another type (`Pointer.view`) goes through the
bytes, see `Bytes.lean`; the operations here do not know the difference.

Not in Isabelle: static cells, the borrows, the reason why something is stuck,
`Drop` implementations, and that a panic ends the scopes it leaves.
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
    heap_cells := m.heap_cells.push s, heap_blocks := m.heap_blocks.push { ty := t, counted := true }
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

/-! ## `Rc` and clone -/

/-- `RL_Store.strong_count`. -/
def Mem.strong_count (m : Mem) (h : Nat) : Nat :=
  if m.live (.HeapCell h) && !m.dying.contains h then m.rc_extra.count h + 1 else 0

/-- An `Rc` counts its owners in front of the value. Its pointer has to be one that may write
there: one that was made from a reference to the value may not. -/
def write_counters (p : Pointer) : Act Unit :=
  if p.tag = 0 then pure () else access .Write { root := p.root, path := [.NamedField COUNTERS], tag := p.tag }

/-- The memory after a shared reference to the target of `p` was made: all of it that is not in a cell
has been read. -/
def Mem.read_frozen (m : Mem) (p : Pointer) : Option Mem :=
  if !m.aliasing then some m
  else match m.borrows.lookup p.root with
    | none => some m
    | some bs =>
      let t := m.type_at p
      m.access_ways .Read p bs (((m.ways_to p (frozen_parts m.ge (type_fuel m.ge t) t)).filter (·.2)).map (·.1))

/-- What the functions of an `Rc` do before they use its counters: they make a shared reference to
the counters and the value. -/
def use_counters (p : Pointer) : Act Unit := do
  set_mem (← require_v ((← get_mem).read_frozen p) .Alias)
  write_counters p

/-- `RL_Store.retain_rc`: one more owner for the value at `p`. `weak`: made by a `Weak`, which has
references to the counters alone. -/
def retain_rc (p : Pointer) (weak : Bool := false) : Act Val := do
  let .HeapCell h := p.root | stuck .BadFree
  if !(← look (·.live p.root)) then stuck .Dangling
  else if ← look (·.dying.contains h) then stuck .Contract
  else do
    if weak then write_counters p else use_counters p
    modify_mem fun m => { m with rc_extra := h :: m.rc_extra }
    return .VRc p

/-- `RL_Store.clone_val`: the derived `clone` of the value `v` at the place `p`.
`user` gives the written `Clone::clone` of a type, if it has one; Isabelle does
not have these. -/
def clone_at (user : AdtId → Option (Pointer → Act Val)) : Nat → Pointer → Val → Act Val
  | 0, _, _ => emit .ResTimeout
  | k + 1, p, v =>
    let parts := fun (p : Pointer) (vs : List Val) => vs.zipIdx.mapM fun (x, i) => clone_at user k (p.sub (.TupleIdx i)) x
    let fields := fun (fs : List (SymId × Val)) => fs.mapM fun (n, x) => return (n, ← clone_at user k (p.sub (.NamedField n)) x)
    match v with
    | .VBox q => do
      let x ← clone_at user k q (← read_place q)
      return .VBox { root := .HeapCell (← alloc_heap (← target_type q) (.Alive x)) }
    | .VRc q => retain_rc q
    | .VWeak h => do
      modify_mem fun m => { m with rc_weak := h :: m.rc_weak }
      return v
    | .VVec _ n => do
      let q ← follow v
      let t ← target_type q
      let vec := fun (h : Nat) => Val.VVec { root := .HeapCell h, elems := some (0, n) } n
      if builtin_copy (← look (·.ge)) t then return vec (← copy_cell false t q)
      match ← read_place q with
      | .VTuple xs => do
        let start := (q.elems.map (·.1)).getD 0
        let ys ← xs.zipIdx.mapM fun (x, i) => clone_at user k ({ q with elems := none }.sub (.TupleIdx (start + i))) x
        return vec (← alloc_heap t (.Alive (.VTuple ys)))
      | _ => stuck
    | .VTuple vs => return .VTuple (← parts p vs)
    | .VCtor c n vs => match user c with
      | some run => run p
      | none => return .VCtor c n (← parts p vs)
    | .VStruct c n fs => match user c with
      | some run => run p
      | none => return .VStruct c n (← fields fs)
    | .VClosure c fs => return .VClosure c (← fields fs)
    | .VManual x => return .VManual (← clone_at user k (p.sub (.TupleIdx 0)) x)
    -- Only what is `Copy` can be cloned in a `MaybeUninit`; it may be a hole.
    | .VMaybe x => return .VMaybe (← if intact x then clone_at user k (p.sub (.TupleIdx 0)) x else pure x)
    | .VRefCell n x =>
      if n < 0 then emit (.ResPanic .AlreadyMutBorrowed)
      else return .VRefCell 0 (← clone_at user k (p.sub (.TupleIdx 1)) x)
    | .VHole | .VRef .Mut _ | .VGuard _ _ _ => stuck
    | _ => return v

/-! ## Drop

A value is dropped in its place, since a `Drop` implementation gets a reference
to it: first the implementation runs, then the parts are dropped in order. A hole
owns nothing, so what was moved out is not dropped. -/

/-- `user`: what `Drop::drop` does to the value of a type at a place, if the type
implements `Drop`. `fuel`: for a drop. `lend`: go on with a new reference to a place, which is
protected until then. -/
structure Dropper where
  fuel : Nat
  user : AdtId → Option (Pointer → Act Unit)
  lend : Pointer → (Pointer → Act Unit) → Act Unit := fun p a => a p

mutual

/-- Dropping the value does something. -/
def needs_drop (d : Dropper) : Val → Bool
  | .VBox _ | .VRc _ | .VWeak _ | .VVec _ _ | .VGuard _ _ _ => true
  | .VTuple vs => any_needs_drop d vs
  | .VUnion c _ => (d.user c).isSome
  | .VCtor c _ vs => (d.user c).isSome || any_needs_drop d vs
  | .VStruct c _ fs => (d.user c).isSome || any_field_needs_drop d fs
  | .VClosure _ fs => any_field_needs_drop d fs
  | .VRefCell _ v => needs_drop d v
  | _ => false

def any_needs_drop (d : Dropper) : List Val → Bool
  | [] => false
  | v :: vs => needs_drop d v || any_needs_drop d vs

def any_field_needs_drop (d : Dropper) : List (SymId × Val) → Bool
  | [] => false
  | (_, v) :: fs => needs_drop d v || any_field_needs_drop d fs

end

/-- A type that implements `Drop` is in the value, not counting what a pointer leads to. -/
def runs_user (d : Dropper) : Val → Bool := Val.any fun v => match v with
  | .VCtor c _ _ | .VStruct c _ _ | .VUnion c _ => if (d.user c).isSome then some true else none
  | .VManual _ | .VMaybe _ => some false
  | _ => none

/-- An implementation of `Drop` runs for a part of the value, while the value as a whole is lent to
the function that drops it. -/
def lent_whole (d : Dropper) (v : Val) : Bool :=
  (match v with
    | .VTuple vs | .VCtor _ _ vs => vs.any (runs_user d)
    | .VStruct _ _ fs | .VClosure _ fs => fs.any (runs_user d ·.2)
    | .VRefCell _ v => runs_user d v
    | _ => false) && intact v

/-- `RL_Cleanup.free_cell`: the storage ends. For the aliasing rules this is a
write by the owner, whose tag is `tag`; no call may be left that has a reference
to it as an argument. -/
def free_cell (h : Nat) (tag : Tag := 0) : Act Unit := do
  let a := Address.HeapCell h
  access .Write { root := a, tag }
  if ← look (fun m => (m.borrows.lookup a).any (!·.may_end m.active)) then stuck .Alias
  modify_mem fun m => ({ m with borrows := m.borrows.filter (·.1 != a) }.without_padding a).set_entry a .Dead

/-- Run an action for its effect; if it panics, `rest` runs all the same. -/
def then_always (a rest : Act Unit) : Act Unit := fun m =>
  match a m with
  | (.ResPanic r, m) => match rest m with
    | (.ResVal (), m) => (.ResPanic r, m)
    | other => other
  | (.ResVal (), m) => rest m
  | other => other

/-- One `Weak` less, whose pointer has the tag `tag`. The block of an `Rc` whose value has been
dropped ends with the last one. All `Rc`s together count as one `Weak`: if a `Weak` is dropped that
was not counted, the block ends, too. -/
def release_weak (h : Nat) (tag : Tag := 0) : Act Unit := do
  if !(← look (·.live (.HeapCell h))) then stuck .Dangling
  let counted ← look (·.rc_weak.contains h)
  modify_mem fun m => { m with rc_weak := m.rc_weak.erase h }
  if ← look fun m => !counted || m.dying.contains h && !m.rc_weak.contains h then do
    modify_mem fun m => { m with dying := m.dying.erase h }
    free_cell h tag

/-- The last `Rc` ends: its value is dropped by `a`. All `Rc`s together count as one `Weak`, so
the block stays until that has been done, and longer if there is a `Weak`. -/
def release_last (h : Nat) (tag : Tag) (a : Act Unit) : Act Unit := do
  modify_mem fun m => { m with dying := h :: m.dying, rc_weak := h :: m.rc_weak }
  then_always a (release_weak h tag)

/-- A pointer to a value of a type leads to all of a block that has the size and the
alignment of this type, and that is not of an `Rc`. -/
def Mem.whole_block (m : Mem) (p : Pointer) : Bool :=
  if (m.block p.root).any (·.counted) then false
  else if p.from_start && ((m.block p.root).any fun b => b.align.isNone && match p.elems, b.ty with
      | none, _ => true
      | some (_, n), .TyArray _ size => n = size
      | _, _ => false) then true
  else match m.place p with
    | some (t, 0) => (layout m.ge t).any fun l => m.extent p.root == (l.size, l.align)
    | _ => false

/-- `free_cell` for the target of a `Box`, or for all elements of a `Vec`. -/
def free_block (p : Pointer) : Act Unit := do
  match p.root with
  | .HeapCell h => if ← look fun m => m.live p.root && m.whole_block p then free_cell h p.tag else stuck .BadFree
  | _ => stuck .BadFree

/-- A `Ref` or `RefMut` ends that is counted at `c`. -/
def end_guard (m : Mut) (c : Pointer) : Act Unit := do
  match ← read_place c with
  | .VInt t n => write_place c (.VInt t (if m == .Mut then n + 1 else n - 1))
  | _ => stuck

/-- Drop the value at a place (`RL_Cleanup.release`). Rust has a function for this
(`drop_in_place`), which gets a `&mut` to the value; that is seen if an implementation of `Drop` runs
for a part of it. -/
def drop_at (d : Dropper) : Nat → Pointer → Act Unit
  | 0, _ => emit .ResTimeout
  | k + 1, p => do
    let v ← peek_place p
    let lent := fun (p : Pointer) (v : Val) (a : Pointer → Act Unit) => if lent_whole d v then d.lend p a else a p
    lent p v fun p => do
    let part := fun (p : Pointer) (f : Member) (x : Val) => if needs_drop d x then drop_at d k (p.sub f) else pure ()
    let parts := fun (p : Pointer) (vs : List Val) =>
      let first := (p.elems.map (·.1)).getD 0
      let whole := { p with elems := none }
      vs.zipIdx.foldr (fun (x, i) rest => then_always (part whole (.TupleIdx (first + i)) x) rest) (pure ())
    let fields := fun (fs : List (SymId × Val)) =>
      fs.foldr (fun (n, x) rest => then_always (part p (.NamedField n) x) rest) (pure ())
    let user := fun (c : AdtId) => match d.user c with
      | some run => run p
      | none => pure ()
    match v with
    | .VBox q => do
      modify_mem (·.forget_unowned { root := q.root })
      if ← look (·.live q.root) then then_always (drop_at d k q) (free_block q)
      else if ← look (·.never_there q.root) then pure ()
      -- What is dropped in it is lent first.
      else stuck (if builtin_copy (← look (·.ge)) (← target_type q) then .BadFree else .Dangling)
    | .VRc q => do
      let .HeapCell h := q.root | stuck .BadFree
      if !(← look (·.live q.root)) then stuck .Dangling
      if ← look (·.dying.contains h) then stuck .BadFree
      use_counters q
      if ← look (·.rc_extra.contains h) then modify_mem fun m => { m with rc_extra := m.rc_extra.erase h }
      else release_last h q.tag (drop_at d k q)
    | .VWeak h => release_weak h
    | .VVec p n => do
      let all := p.take n
      if !(← look (·.live p.root)) then stuck .Dangling
      match ← peek_place all with
      | .VTuple vs => then_always (lent all (.VTuple vs) (parts · vs)) (free_block p)
      | _ => stuck .BadFree
    | .VGuard m _ c => end_guard m c
    | .VUnion c _ => user c
    | .VTuple vs => parts p vs
    | .VRefCell _ x => part p (.TupleIdx 1) x
    -- The implementation may have changed the value.
    | .VCtor c _ _ => then_always (user c) do
      match ← peek_place p with
      | .VCtor _ _ vs => parts p vs
      | _ => pure ()
    | .VStruct c _ _ => then_always (user c) do
      match ← peek_place p with
      | .VStruct _ _ fs => fields fs
      | _ => pure ()
    | .VClosure _ fs => fields fs
    | _ => pure ()

/-- `drop_in_place`. -/
def drop_place (d : Dropper) (p : Pointer) : Act Unit := do
  if needs_drop d (← peek_place p) then drop_at d d.fuel p else pure ()

/-! ## The end of a scope -/

/-- The storage of a slot ends. -/
def retire_slot (i : Nat) : Act Unit := fun m =>
  let a := Address.StackSlot i
  let m := { m with
    open_slots := m.open_slots.erase i
    borrows := if m.borrows.isEmpty then [] else m.borrows.filter (·.1 != a) }
  (.ResVal (), (m.without_padding a).set_entry a .Dead)

/-- `RL_Cleanup.cleanup_slot`: drop the value of a slot and end the slot. -/
def cleanup_slot (d : Dropper) (i : Nat) : Act Unit := do
  modify_mem (·.forget_unowned { root := .StackSlot i })
  match ← look (·.stack_slots[i]?) with
  | some (.Alive v) =>
    if needs_drop d v then then_always (drop_place d { root := .StackSlot i }) (retire_slot i) else retire_slot i
  | some .Moved => retire_slot i
  | _ => pure ()

/-- The slots from `n` on that have not ended, without those in `kept`; the last
one first. -/
def Mem.slots_from (m : Mem) (kept : List Nat) (n : Nat) : List Nat :=
  let slots := m.open_slots.takeWhile (n ≤ ·)
  if kept.isEmpty then slots else slots.filter (!kept.contains ·)

/-- `RL_Cleanup.cleanup_scope`. -/
def cleanup_slots (d : Dropper) : List Nat → Act Unit
  | [] => pure ()
  | i :: is => then_always (cleanup_slot d i) (cleanup_slots d is)

/-- `RL_Cleanup.cleanup_from`: end every slot from `n` on, in the reverse order
of their allocation, but for the temporaries that a `let` keeps. -/
def cleanup_from (d : Dropper) (n : Nat) : Act Unit := do
  cleanup_slots d (← look fun m => m.slots_from m.kept n)

/-- Go on with an outcome after some cleaning up. A panic in it takes the place
of the outcome. -/
def after {α : Type} (cleanup : Act Unit) (r : Outcome α) : Act α := fun m =>
  match cleanup m with
  | (.ResVal (), m) => (r, m)
  | (.ResPanic q, m) => (.ResPanic q, m)
  | (.ResStuck w, m) => (.ResStuck w, m)
  | (_, m) => (.ResTimeout, m)

/-- End the slots of a scope that began with slot `n`, whatever its outcome. (Not
inline: otherwise the memory from before the scope is kept until its end, and
every change of it copies the stack.) -/
@[noinline] def end_scope {α : Type} (d : Dropper) (n : Nat) : Outcome α × Mem → Outcome α × Mem
  | (.ResTimeout, m) => (.ResTimeout, m)
  | (.ResStuck w, m) => (.ResStuck w, m)
  | (r, m) => after (cleanup_from d n) r m

/-- `RL_Cleanup.local_scope`: the slots allocated by an action end with it,
however it ends. -/
def local_scope {α : Type} (d : Dropper) (a : Act α) : Act α := fun m =>
  end_scope d m.stack_slots.size (a m)

/-- The end of the scope of a `let`, which began with slot `n` and `kept`. -/
@[noinline] def end_let {α : Type} (d : Dropper) (vars : α → List Nat) (n : Nat) (kept : List Nat) :
    Outcome α × Mem → Outcome α × Mem
  | (.ResTimeout, m) => (.ResTimeout, m)
  | (.ResStuck w, m) => (.ResStuck w, m)
  | (r, m) =>
    let slots := match r with
      | .ResVal x => m.slots_from (vars x ++ m.kept) n
      | _ => m.slots_from kept n
    after (cleanup_slots d slots) r { m with kept }

/-- The scope of a `let` (`RL_Cleanup.end_let`): the slots allocated by the action
end with it, but for the variables, whose slots `vars` tells, and for the
temporaries that were kept for them. If the action is left before its end, all
slots end. -/
def let_scope {α : Type} (d : Dropper) (vars : α → List Nat) (a : Act α) : Act α := fun m =>
  end_let d vars m.stack_slots.size m.kept (a m)

/-- A temporary of type `t`; with `ext`, one that the `let` under way keeps. -/
def alloc_temp (ext : Bool) (t : Ty) (v : Val) : Act Pointer := fun m =>
  let n := m.stack_slots.size
  let s := value_slot v
  (.ResVal { root := .StackSlot n },
    { m with
      stack_slots := m.stack_slots.push s
      slot_blocks := m.slot_blocks.push { ty := t }
      open_slots := n :: m.open_slots
      kept := if ext then n :: m.kept else m.kept }.sorted_out (.StackSlot n) t s)

/-- The type of a value that is dropped, if the value tells it. -/
def dropped_type : Val → Ty
  | .VCtor c _ _ | .VStruct c _ _ => .TyAdt ⟨c.path, some c.path⟩ c.args
  | _ => .TyInfer

/-- `RL_Cleanup.discard`: drop a value that is in no place. -/
def discard (d : Dropper) (v : Val) : Act Unit := do
  if needs_drop d v then
    match (← alloc_slot (dropped_type v) (.Alive v)).root with
    | .StackSlot i => cleanup_slot d i
    | _ => pure ()
  else pure ()

/-- Run an action while a value is at hand that is in no place yet: it is
dropped if the action is left before its end. -/
def holding {α : Type} (d : Dropper) (v : Val) (a : Act α) : Act α := fun m =>
  match a m with
  | (.ResVal x, m) => (.ResVal x, m)
  | (.ResTimeout, m) => (.ResTimeout, m)
  | (.ResStuck w, m) => (.ResStuck w, m)
  | (r, m) => after (discard d v) r m

/-- `RL_Cleanup.assign_place`: drop what was at the place, then write. -/
def assign_place (d : Dropper) (p : Pointer) (v : Val) : Act Unit := do
  holding d v (drop_place d p)
  write_place p v

/-! ## The end of a call -/

/-- The access that the end of a call makes for the arguments that it protected. -/
def end_guards : List (Address × Tag) → Act Unit
  | [] => pure ()
  | (a, tag) :: rest => do
    let m ← get_mem
    match m.borrows.lookup a with
    | none => pure ()
    | some bs => do
      let bs ← require_v (bs.end_call m.active (m.exposed_tags a) tag) .Alias
      set_mem { m with borrows := m.borrows.map fun x => if x.1 = a then (x.1, bs) else x }
    end_guards rest

@[noinline] def end_call {α : Type} (outer : List (Address × Tag)) : Outcome α × Mem → Outcome α × Mem
  | (.ResTimeout, m) => (.ResTimeout, m)
  | (.ResStuck w, m) => (.ResStuck w, m)
  | (r, m) => after (end_guards m.guarded) r { m with guarded := outer }

/-- A call, with an end for the arguments that it protects. -/
def guarded_call {α : Type} (a : Act α) : Act α := fun m =>
  let outer := m.guarded
  end_call outer (a { m with guarded := [] })

/-- The pointer of a new `Rc` or `Weak` to the value of type `t` in the cell `h`. -/
def owner_pointer (t : Ty) (h : Nat) : Act Pointer := look (·.retype t { root := .HeapCell h })

/-! ## Numeric addresses -/

/-- The address of a pointer. -/
def address_number (p : Pointer) : Act Nat := do
  modify_mem (·.with_address p.root)
  require_v (← look (·.address p))

/-- The address of a function. -/
def function_cell (v : Val) : Act Pointer := do
  modify_mem (·.with_function v)
  require_v (← look (·.pointer_of v))

/-- A pointer becomes a number that may become a pointer again. -/
def expose_pointer (p : Pointer) : Act Nat := do
  let n ← address_number p
  if p.tag != ANY_TAG then
    modify_mem fun m => { m with exposed := (p.root, p.tag) :: m.exposed.filter (· != (p.root, p.tag)) }
  return n

/-- The pointer to a `t` at an address in a storage to which a pointer was exposed and that
has not ended, or at the end of one; otherwise, only an address, which may become one of a storage
when the pointer is moved. Rust leaves open which one of the exposed pointers it stands for
(`ANY_TAG`). `length`: that of a slice. -/
def from_exposed (t : Ty) (n : Nat) (length : Option Nat := none) : Act Val := do
  let found ← look fun m =>
    let near := (m.exposed.map (·.1)).eraseDups.filterMap fun a => do
      let start ← (← m.block a).address
      let size := (m.extent a).1
      let pointer := match length, t with
        | some k, .TySlice u => m.slice_at a ANY_TAG u (n - start) k
        | some k, _ => m.slice_at a ANY_TAG (.TyInt .U8) (n - start) k
        | none, _ => m.pointer_at a ANY_TAG t (n - start)
      if m.live a && start ≤ n && n ≤ start + size then some (decide (n < start + size), pointer) else none
    ((near.find? (·.1)).orElse fun _ => near.head?).map (·.2)
  return match found with
    | some p => .VPtr p
    | none => .VAddr n length true

/-! ## Borrows that nobody has -/

mutual

/-- The tags in a value, added to `s`. -/
def add_tags : Val → Std.HashSet Tag → Std.HashSet Tag
  | .VRef _ p, s | .VPtr p, s | .VBox p, s | .VRc p, s | .VVec p _, s => s.insert p.tag
  | .VGuard _ p c, s => (s.insert p.tag).insert c.tag
  | .VUnion _ bs, s | .VRaw bs, s => add_byte_tags bs s
  | .VTuple vs, s | .VCtor _ _ vs, s => add_all_tags vs s
  | .VStruct _ _ fs, s | .VClosure _ fs, s => add_field_tags fs s
  | .VManual v, s | .VMaybe v, s | .VRefCell _ v, s => add_tags v s
  | _, s => s

def add_all_tags : List Val → Std.HashSet Tag → Std.HashSet Tag
  | [], s => s
  | v :: vs, s => add_all_tags vs (add_tags v s)

def add_field_tags : List (SymId × Val) → Std.HashSet Tag → Std.HashSet Tag
  | [], s => s
  | (_, v) :: fs, s => add_field_tags fs (add_tags v s)

def add_byte_tags : List AByte → Std.HashSet Tag → Std.HashSet Tag
  | [], s => s
  | .Part v _ :: bs, s => add_byte_tags bs (add_tags v s)
  | _ :: bs, s => add_byte_tags bs s

end

/-- The tags in the memory. -/
def Mem.tags (m : Mem) : Std.HashSet Tag :=
  let add := fun (s : Std.HashSet Tag) (x : SlotState) => match x with
    | .Alive v => add_tags v s
    | _ => s
  let exposed := m.exposed.foldl (fun s x => s.insert x.2) {}
  let slots := m.open_slots.foldl (fun s i => add s (m.stack_slots.getD i .Dead)) exposed
  m.static_cells.foldl add (m.heap_cells.foldl add slots)

/-- The borrows without those made since the tag `first` that are not in `used`, are
not guarded, and that no other one was made from. -/
def Borrows.sweep (active : Guard → Bool) (first : Tag) (used : Std.HashSet Tag) (bs : Borrows) :
    Borrows × Std.HashSet Tag :=
  let (kept, used) := bs.foldl (fun (kept, used) b =>
    if b.tag < first || used.contains b.tag || b.guard.any active then (b :: kept, used.insert b.parent)
    else (kept, used)) ([], used)
  (kept.reverse, used)

/-- Forget borrows that can never be used again. This is called before every round of
a loop that began with the next tag `first`: a value that is in use outside of the
memory at that point is older than the loop, so all newer tags that are left are in
the memory. It changes no outcome; without it, a loop would get slower with every
round. It is only done when there are more than `limit` borrows of the loop, to be
worth a look at the whole memory; the result has the next limit. -/
def Mem.sweep (m : Mem) (first : Tag) (limit : Nat) : Mem × Nat :=
  let count := fun (m : Mem) => (m.borrows.map fun (_, bs) => bs.countP (first ≤ ·.tag)).sum
  if count m ≤ limit then (m, limit)
  else
    let (borrows, _) := m.borrows.foldr (fun (a, bs) (rest, used) =>
      let (bs, used) := bs.sweep m.active first used
      ((a, bs) :: rest, used)) ([], m.tags)
    let m := { m with borrows }
    (m, 16 + 2 * count m)

/-- Everything a run allocated has ended: what is checked at the end of a run
that returns. -/
def memory_clean (m : Mem) : Bool :=
  m.open_slots.isEmpty && m.rc_extra.isEmpty &&
    (m.heap_cells.all (· == .Dead) || m.heap_cells.zipIdx.all fun (s, h) => s == .Dead || m.no_block (.HeapCell h))

end RustLight
