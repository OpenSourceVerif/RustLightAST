import RustLight.Semantics.Borrows
import RustLight.Semantics.Events
import Std.Data.HashSet

/-!
# Memory

The memory model of `theories/semantics/RL_Store.thy` and `RL_Cleanup.thy`.

The memory is growing sequences of storage: the slots of the stack, the cells of
the heap, and the cells of statics and constants. Each entry holds one whole
value, or says that there is none: `Moved` is storage without a value, which may
be written; `Dead` is storage that has ended. An index is never used twice, so a
pointer to storage that has ended is found out: every access to a `Dead` entry is
stuck.

The layers are: the entries and the parts of a value; accesses, which also keep
the aliasing rules; drop; the end of scopes.

Not in Isabelle: static cells, the borrows, the reason why something is stuck,
`Drop` implementations, and that a panic ends the scopes it leaves.
-/

namespace RustSource

/-! ## The state of storage -/

/-- `RL_Store.slot_state`. -/
inductive SlotState
  | Alive (v : Val)
  | Moved
  | Dead
  deriving Repr, BEq, Inhabited

/-- `RL_Store.memory`, and more.

* `open_slots`: the slots that have not ended, the last one first;
* `rc_extra`: a live cell owned by `Rc`s has one owner that is not counted, and
  is in this list once for every further owner;
* `rc_weak`: a cell once for every `Weak` to it; `dying`: the cells of `Rc` whose
  last owner is being dropped;
* `statics`: the cells of the statics that are initialised. `readonly`: the
  static cells that may not be written;
* `kept`: the temporaries of the `let` under way that live as long as its
  variables;
* `borrows`, `next_tag`: the borrows of a storage, if there are any; the next
  tag. `aliasing`: the aliasing rules are checked. -/
structure Mem where
  stack_slots : Array SlotState := #[]
  open_slots : List Nat := []
  heap_cells : Array SlotState := #[]
  rc_extra : List Nat := []
  rc_weak : List Nat := []
  dying : List Nat := []
  static_cells : Array SlotState := #[]
  statics : List (PathId × Nat) := []
  readonly : List Nat := []
  kept : List Nat := []
  borrows : List (Address × Borrows) := []
  next_tag : Tag := 1
  aliasing : Bool := true
  deriving Repr, BEq, Inhabited

/-- `RL_Store.slot_value`. -/
def slot_value : SlotState → Option Val
  | .Alive v => some v
  | .Moved => some .VHole
  | .Dead => none

/-- `RL_Store.value_slot`. -/
def value_slot : Val → SlotState
  | .VHole => .Moved
  | v => .Alive v

def Mem.entry (m : Mem) : Address → Option SlotState
  | .StackSlot n => m.stack_slots[n]?
  | .HeapCell h => m.heap_cells[h]?
  | .StaticCell n => m.static_cells[n]?

/-- `RL_Store.root_value`: what an address holds; `none` if it is dead or was
never allocated. -/
def Mem.root_value (m : Mem) (a : Address) : Option Val :=
  (m.entry a).bind slot_value

/-- `RL_Store.live`. -/
def Mem.live (m : Mem) (a : Address) : Bool :=
  (m.root_value a).isSome

def Mem.set_entry (m : Mem) (a : Address) (s : SlotState) : Mem :=
  match a with
  | .StackSlot n => { m with stack_slots := m.stack_slots.setIfInBounds n s }
  | .HeapCell h => { m with heap_cells := m.heap_cells.setIfInBounds h s }
  | .StaticCell n => { m with static_cells := m.static_cells.setIfInBounds n s }

/-! ## Parts of a value -/

/-- `RL_Store.field_value`. Not Isabelle's: a byte of a literal is a part of it
(there it is copied to a new slot). -/
def field_value : Val → Member → Option Val
  | .VTuple vs, .TupleIdx i | .VCtor _ _ vs, .TupleIdx i => vs[i]?
  | .VStruct _ _ fs, .NamedField n | .VClosure _ fs, .NamedField n => fs.lookup n
  | .VStr bs, .TupleIdx i => bs[i]?.map fun b => .VInt .U8 b.toNat
  | .VManual v, .TupleIdx 0 | .VRefCell _ v, .TupleIdx 1 => some v
  | .VRefCell n _, .TupleIdx 0 => some (.VInt .Isize n)
  | _, _ => none

/-- `RL_Store.replace_field`. -/
def replace_field : Val → Member → Val → Option Val
  | .VTuple vs, .TupleIdx i, v => some (.VTuple (vs.set i v))
  | .VCtor c n vs, .TupleIdx i, v => some (.VCtor c n (vs.set i v))
  | .VStruct c n fs, .NamedField k, v => some (.VStruct c n (fs.map fun f => if f.1 = k then (f.1, v) else f))
  | .VClosure c fs, .NamedField k, v => some (.VClosure c (fs.map fun f => if f.1 = k then (f.1, v) else f))
  | .VManual _, .TupleIdx 0, v => some (.VManual v)
  | .VRefCell n _, .TupleIdx 1, v => some (.VRefCell n v)
  | .VRefCell _ v, .TupleIdx 0, .VInt _ n => some (.VRefCell n v)
  | _, _, _ => none

/-- `RL_Store.project_value`. -/
def project_value : List Member → Val → Option Val
  | [], v => some v
  | f :: fs, v => (field_value v f).bind (project_value fs)

/-- `RL_Store.replace_at`. -/
def replace_at : List Member → Val → Val → Option Val
  | [], _, v => some v
  | f :: fs, old, v => do
    let child ← field_value old f
    let x ← replace_at fs child v
    replace_field old f x

/-- The `n` elements from `start` on of an array, or bytes of a literal. -/
def elements (start n : Nat) : Val → Option Val
  | .VTuple vs => if start + n ≤ vs.length then some (.VTuple ((vs.drop start).take n)) else none
  | .VStr bs => if start + n ≤ bs.length then some (.VStr ((bs.drop start).take n)) else none
  | _ => none

/-- The number of elements of an array, or of bytes of a literal. -/
def array_length : Val → Option Nat
  | .VTuple vs => some vs.length
  | .VStr bs => some bs.length
  | _ => none

/-- What a pointer leads to, holes included. -/
def Mem.peek (m : Mem) (p : Pointer) : Option Val := do
  let v ← project_value p.path (← m.root_value p.root)
  match p.elems with
  | none => some v
  | some (start, n) => elements start n v

/-- The array with other values for the elements from `start` on. -/
def replace_elements (start : Nat) (ws : List Val) : Val → Option Val
  | .VTuple vs => if start + ws.length ≤ vs.length then some (.VTuple (vs.take start ++ ws ++ vs.drop (start + ws.length))) else none
  | _ => none

/-- The value `v` in the place of the target of a pointer into the value `old`. -/
def replace_target (p : Pointer) (old v : Val) : Option Val :=
  match p.elems with
  | none => replace_at p.path old v
  | some (start, n) => do
    let ws ← match v with
      | .VTuple ws => if ws.length = n then some ws else none
      | .VHole => some (List.replicate n .VHole)
      | _ => none
    replace_at p.path old (← replace_elements start ws (← project_value p.path old))

/-- `RL_Store.replace_root` at the target of a pointer. Nothing is dropped, and the
borrows are not looked at. If there is no such place, nothing changes. -/
def Mem.write (m : Mem) (p : Pointer) (v : Val) : Mem :=
  match (m.root_value p.root).bind (replace_target p · v) with
  | some x => m.set_entry p.root (value_slot x)
  | none => m

/-- Why the path does not lead to a part of the value. -/
def why_no_part : List Member → Val → Fault
  | [], _ => .Unknown
  | f :: fs, v => match field_value v f, f with
    | some x, _ => why_no_part fs x
    | none, .TupleIdx i => if v == .VHole then .Uninit else if (array_length v).any (· ≤ i) then .Bounds else .Invalid
    | none, _ => if v == .VHole then .Uninit else .Invalid

/-- Why there is no whole value at the target of a pointer. -/
def Mem.why (m : Mem) (p : Pointer) : Fault :=
  match m.root_value p.root with
  | none => .Dangling
  | some v => match project_value p.path v with
    | none => why_no_part p.path v
    | some x => match p.elems with
      | none => if intact x then .Unknown else .Uninit
      | some (start, n) => if x == .VHole then .Uninit else match elements start n x with
        | none => .Bounds
        | some y => if intact y then .Unknown else .Uninit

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

/-- `RL_Store.alloc_slot`: a new slot, at the end of the stack. -/
def alloc_slot (s : SlotState) : Act Pointer := fun m =>
  let n := m.stack_slots.size
  (.ResVal { root := .StackSlot n }, { m with stack_slots := m.stack_slots.push s, open_slots := n :: m.open_slots })

/-- The slot that the next allocation gets. -/
def next_slot : Act Nat := look (·.stack_slots.size)

/-- `RL_Store.alloc_heap`. -/
def alloc_heap (s : SlotState) : Act Nat := fun m =>
  (.ResVal m.heap_cells.size, { m with heap_cells := m.heap_cells.push s })

/-- A cell for a static or a constant, which never ends. -/
def alloc_static (v : Val) (writable : Bool) : Act Nat := fun m =>
  let n := m.static_cells.size
  (.ResVal n, { m with
    static_cells := m.static_cells.push (value_slot v)
    readonly := if writable then m.readonly else n :: m.readonly })

/-! ## Accesses -/

/-- The call with an argument in this slot has not returned. -/
def Mem.active (m : Mem) (g : Guard) : Bool := m.live (.StackSlot g.slot)

/-- What a pointer covers, if anything, as a part of the value at its address. -/
def Pointer.ways (p : Pointer) : List Way :=
  let way := p.path.map .of
  match p.elems with
  | none => [way]
  | some (start, n) => if n = 0 then [] else [way ++ [.Items start (start + n)]]

/-- The borrows after an access to the target of a pointer. -/
def Mem.access (m : Mem) (a : Access) (p : Pointer) : Option Mem :=
  if !m.aliasing then some m
  else match m.borrows.lookup p.root with
    | none => if p.tag = 0 then some m else none
    | some bs => (Borrows.access m.active a p.tag p.ways bs).map fun bs =>
      { m with borrows := m.borrows.map fun x => if x.1 = p.root then (x.1, bs) else x }

def access (a : Access) (p : Pointer) : Act Unit := do
  set_mem (← require_v ((← get_mem).access a p) .Alias)

/-- `RL_Store.peek_place`. This is not an access. -/
def peek_place (p : Pointer) : Act Val := fun m =>
  match m.peek p with
  | some v => (.ResVal v, m)
  | none => (.ResStuck (m.why p), m)

/-- A pointer `n` elements behind something that is not an array has
`elems = some (n, 0)`. There is nothing to be accessed. -/
def Pointer.behind (p : Pointer) : Bool := p.elems.any fun (start, n) => 0 < start && n = 0

/-- `RL_Store.read_place`: the value at a place, which must be whole. -/
def read_place (p : Pointer) : Act Val := do
  let v ← peek_place p
  if p.behind then stuck .Bounds else
  if !intact v then stuck .Uninit
  else do
    access .Read p
    return v

/-- Not a constant or an immutable static. -/
def may_write (a : Address) : Act Bool := look fun m =>
  match a with
  | .StaticCell n => !m.readonly.contains n
  | _ => true

/-- `RL_Store.write_place`. Nothing is dropped. -/
def write_place (p : Pointer) (v : Val) : Act Unit := do
  let _ ← peek_place p
  if !(← may_write p.root) then stuck .ReadOnly
  else if p.behind then stuck .Bounds
  else do
    access .Write p
    modify_mem (·.write p v)

/-- `RL_Store.move_place`: the value at a place, which becomes a hole. For the
aliasing rules this is a read. -/
def move_place (p : Pointer) : Act Val := do
  let v ← read_place p
  modify_mem (·.write p .VHole)
  return v

/-- `RL_Store.pointer_place`: what a pointer points to. -/
def pointer_place : Val → Option Pointer
  | .VRef _ p | .VPtr p => some p
  | .VBox h tag => some { root := .HeapCell h, tag }
  | .VRc h => some { root := .HeapCell h }
  | .VVec h n => some { root := .HeapCell h, elems := some (0, n) }
  | .VGuard _ p => some (p.sub (.TupleIdx 1))
  | _ => none

/-- The target of a pointer, to go there. -/
def follow (v : Val) : Act Pointer :=
  match v with
  | .VAddr _ => stuck .NoStorage
  | _ => require_v (pointer_place v)

/-- A new reference to the target of `p`, made from it. `ps` are the parts of the
target, each with whether it is frozen; `guard`: the reference is an argument of a call. The target must be there. -/
def reborrow (m : Mut) (guard : Option Guard) (ps : List (List Member × Bool)) (p : Pointer) : Act Pointer := do
  let _ ← peek_place p
  let s ← get_mem
  if !s.aliasing then return p
  else do
    let old := (s.borrows.lookup p.root).getD []
    let parts := p.ways.flatMap fun way => ps.map fun (q, frozen) => (way ++ q.map .of, frozen)
    let (tag, bs) ← require_v (old.reborrow s.active p.tag s.next_tag m guard parts) .Alias
    let borrows := if s.borrows.any (·.1 == p.root)
      then s.borrows.map fun x => if x.1 = p.root then (x.1, bs) else x
      else (p.root, bs) :: s.borrows
    set_mem { s with borrows, next_tag := s.next_tag + 1 }
    return { p with tag }

/-! ## `Rc` and clone -/

/-- `RL_Store.strong_count`. -/
def Mem.strong_count (m : Mem) (h : Nat) : Nat :=
  if m.live (.HeapCell h) && !m.dying.contains h then m.rc_extra.count h + 1 else 0

/-- `RL_Store.retain_rc`: one more owner. -/
def retain_rc (h : Nat) : Act Val := do
  let m ← get_mem
  if m.live (.HeapCell h) then do
    set_mem { m with rc_extra := h :: m.rc_extra }
    return .VRc h
  else stuck .Dangling

/-- `RL_Store.clone_val`: the derived `clone` of the value `v` at the place `p`.
`user` gives the written `Clone::clone` of a type, if it has one; Isabelle does
not have these. -/
def clone_at (user : AdtId → Option (Pointer → Act Val)) : Nat → Pointer → Val → Act Val
  | 0, _, _ => emit .ResTimeout
  | k + 1, p, v =>
    let parts := fun (p : Pointer) (vs : List Val) => vs.zipIdx.mapM fun (x, i) => clone_at user k (p.sub (.TupleIdx i)) x
    let fields := fun (fs : List (SymId × Val)) => fs.mapM fun (n, x) => return (n, ← clone_at user k (p.sub (.NamedField n)) x)
    match v with
    | .VBox h tag => do
      let q : Pointer := { root := .HeapCell h, tag }
      return .VBox (← alloc_heap (.Alive (← clone_at user k q (← read_place q)))) 0
    | .VRc h => retain_rc h
    | .VWeak h => do
      modify_mem fun m => { m with rc_weak := h :: m.rc_weak }
      return v
    | .VVec h n => do
      let q : Pointer := { root := .HeapCell h }
      match ← read_place { q with elems := some (0, n) } with
      | .VTuple xs => return .VVec (← alloc_heap (.Alive (.VTuple (← parts q xs)))) n
      | _ => stuck
    | .VTuple vs => return .VTuple (← parts p vs)
    | .VCtor c n vs => match user c with
      | some run => run p
      | none => return .VCtor c n (← parts p vs)
    | .VStruct c n fs => match user c with
      | some run => run p
      | none => return .VStruct c n (← fields fs)
    | .VClosure c fs => return .VClosure c (← fields fs)
    -- Only what is `Copy` can be cloned in a `MaybeUninit`; it may be a hole.
    | .VManual x => return .VManual (← if intact x then clone_at user k (p.sub (.TupleIdx 0)) x else pure x)
    | .VRefCell n x =>
      if n < 0 then emit (.ResPanic .AlreadyMutBorrowed)
      else return .VRefCell 0 (← clone_at user k (p.sub (.TupleIdx 1)) x)
    | .VHole | .VRef .Mut _ | .VGuard _ _ => stuck
    | _ => return v

/-! ## Drop

A value is dropped in its place, since a `Drop` implementation gets a reference
to it: first the implementation runs, then the parts are dropped in order. A hole
owns nothing, so what was moved out is not dropped. -/

/-- What `Drop::drop` does to the value of a type at a place, if the type
implements `Drop`, and the fuel for a drop. -/
structure Dropper where
  fuel : Nat
  user : AdtId → Option (Pointer → Act Unit)

mutual

/-- Dropping the value does something. -/
def needs_drop (d : Dropper) : Val → Bool
  | .VBox _ _ | .VRc _ | .VWeak _ | .VVec _ _ | .VGuard _ _ => true
  | .VTuple vs => any_needs_drop d vs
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

/-- `RL_Cleanup.free_cell`: the storage ends. For the aliasing rules this is a
write by the owner, whose tag is `tag`; no call may be left that has a reference
to it as an argument. -/
def free_cell (h : Nat) (tag : Tag := 0) : Act Unit := do
  let a := Address.HeapCell h
  access .Write { root := a, tag }
  if ← look (fun m => (m.borrows.lookup a).any (!·.may_end m.active)) then stuck .Alias
  modify_mem fun m => { m with borrows := m.borrows.filter (·.1 != a) }.set_entry a .Dead

/-- Run an action for its effect; if it panics, `rest` runs all the same. -/
def then_always (a rest : Act Unit) : Act Unit := fun m =>
  match a m with
  | (.ResPanic r, m) => match rest m with
    | (.ResVal (), m) => (.ResPanic r, m)
    | other => other
  | (.ResVal (), m) => rest m
  | other => other

/-- The `Ref` or `RefMut` for the `RefCell` at `p` ends. -/
def end_guard (m : Mut) (p : Pointer) : Act Unit := do
  let q := p.sub (.TupleIdx 0)
  match m, ← read_place q with
  | .Shared, .VInt t n => write_place q (.VInt t (n - 1))
  | .Mut, .VInt t _ => write_place q (.VInt t 0)
  | _, _ => stuck

/-- Drop the value at a place (`RL_Cleanup.release`). -/
def drop_at (d : Dropper) : Nat → Pointer → Act Unit
  | 0, _ => emit .ResTimeout
  | k + 1, p => do
    let v ← peek_place p
    let part := fun (p : Pointer) (f : Member) (x : Val) => if needs_drop d x then drop_at d k (p.sub f) else pure ()
    let parts := fun (p : Pointer) (vs : List Val) =>
      vs.zipIdx.foldr (fun (x, i) rest => then_always (part p (.TupleIdx i) x) rest) (pure ())
    let fields := fun (fs : List (SymId × Val)) =>
      fs.foldr (fun (n, x) rest => then_always (part p (.NamedField n) x) rest) (pure ())
    let user := fun (c : AdtId) => match d.user c with
      | some run => run p
      | none => pure ()
    match v with
    | .VBox h tag => do
      if ← look (·.live (.HeapCell h)) then then_always (drop_at d k { root := .HeapCell h, tag }) (free_cell h tag)
      else stuck .BadFree
    | .VRc h => do
      if !(← look (·.live (.HeapCell h))) then stuck .BadFree
      else if ← look (·.rc_extra.contains h) then modify_mem fun m => { m with rc_extra := m.rc_extra.erase h }
      else do
        modify_mem fun m => { m with dying := h :: m.dying }
        then_always (drop_at d k { root := .HeapCell h }) (free_cell h)
        modify_mem fun m => { m with dying := m.dying.erase h }
    | .VWeak h => modify_mem fun m => { m with rc_weak := m.rc_weak.erase h }
    | .VVec h n => do
      let q : Pointer := { root := .HeapCell h }
      match ← look (·.root_value q.root) with
      | some (.VTuple vs) => then_always (parts q (vs.take n)) (free_cell h)
      | _ => stuck .BadFree
    | .VGuard m p => end_guard m p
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
  (.ResVal (), m.set_entry a .Dead)

/-- `RL_Cleanup.cleanup_slot`: drop the value of a slot and end the slot. -/
def cleanup_slot (d : Dropper) (i : Nat) : Act Unit := do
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

/-- A temporary; with `ext`, one that the `let` under way keeps. -/
def alloc_temp (ext : Bool) (v : Val) : Act Pointer := fun m =>
  let n := m.stack_slots.size
  (.ResVal { root := .StackSlot n },
    { m with
      stack_slots := m.stack_slots.push (value_slot v)
      open_slots := n :: m.open_slots
      kept := if ext then n :: m.kept else m.kept })

/-- `RL_Cleanup.discard`: drop a value that is in no place. -/
def discard (d : Dropper) (v : Val) : Act Unit := do
  if needs_drop d v then
    match (← alloc_slot (.Alive v)).root with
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

/-! ## Borrows that nobody has -/

mutual

/-- The tags in a value, added to `s`. -/
def add_tags : Val → Std.HashSet Tag → Std.HashSet Tag
  | .VRef _ p, s | .VPtr p, s | .VGuard _ p, s => s.insert p.tag
  | .VBox _ tag, s => s.insert tag
  | .VTuple vs, s | .VCtor _ _ vs, s => add_all_tags vs s
  | .VStruct _ _ fs, s | .VClosure _ fs, s => add_field_tags fs s
  | .VManual v, s | .VRefCell _ v, s => add_tags v s
  | _, s => s

def add_all_tags : List Val → Std.HashSet Tag → Std.HashSet Tag
  | [], s => s
  | v :: vs, s => add_all_tags vs (add_tags v s)

def add_field_tags : List (SymId × Val) → Std.HashSet Tag → Std.HashSet Tag
  | [], s => s
  | (_, v) :: fs, s => add_field_tags fs (add_tags v s)

end

/-- The tags in the memory. -/
def Mem.tags (m : Mem) : Std.HashSet Tag :=
  let add := fun (s : Std.HashSet Tag) (x : SlotState) => match x with
    | .Alive v => add_tags v s
    | _ => s
  let slots := m.open_slots.foldl (fun s i => add s (m.stack_slots.getD i .Dead)) {}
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
  m.open_slots.isEmpty && m.heap_cells.all (· == .Dead) && m.rc_extra.isEmpty

end RustSource
