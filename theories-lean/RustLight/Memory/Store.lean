import RustLight.Memory.Outcome
import RustLight.Memory.TreeBorrows
import RustLight.Memory.Layout

/-!
# Storage

The state of the memory of `theories/semantics/memory/RL_Store.thy`, and the parts of the
values in it.

The memory is growing sequences of storage: the slots of the stack, the cells of
the heap, and the cells of statics and constants. Each entry holds one whole
value, or says that there is none: `Moved` is storage without a value, which may
be written; `Dead` is storage that has ended. An index is never used twice, so a
pointer to storage that has ended is found out: every access to a `Dead` entry is
stuck.

Not in Isabelle: static cells, the borrows, and what is known about a storage
besides its value: its type, and its address if the program has asked for it.
-/

namespace RustLight

/-! ## The state of storage -/

/-- `RL_Store.stack_slot` and `RL_Store.heap_cell`, which has the number of the `Rc`s in it, too. Here
it is in the `Block`. -/
inductive SlotState
  | Alive (v : Val)
  | Moved
  | Dead
  deriving Repr, BEq, Inhabited

/-- The numbers in front of the value of an `Rc`. `strong`: its `Rc`s; without one the value is dropped,
or is being dropped. `weak`: its `Weak`s, and one more for all `Rc`s together until the value has been
dropped. The block ends when there is none. -/
structure Counts where
  strong : Nat := 1
  weak : Nat := 1
  deriving Repr, Inhabited

/-- What is known about a storage: the type it was made for, its alignment if that is
not the one of the type, and its numeric address, once it has one. `counts`: the numbers of
its owners, if it belongs to `Rc`s. `absent`: for Rust there is only an address, but something
without bytes was found there. -/
structure Block where
  ty : Ty
  align : Option Nat := none
  address : Option Nat := none
  counts : Option Counts := none
  absent : Bool := false
  deriving Repr, Inhabited

/-- `RL_Store.memory`, and more.

* `slot_blocks`, `heap_blocks`, `static_blocks`: a `Block` for each storage;
* `open_slots`: the slots that have not ended, the last one first;
* `statics`: the cells of the statics that are initialised. `readonly`: the
  static cells that may not be written;
* `literals`, `functions`: the static cells of the literals and of the functions whose
  address was taken;
* `padding`: the bytes that were written where the value has none, by storage and offset: between
  its parts, or in the place of another variant;
* `next_address`: where the next storage goes that needs an address; `exposed`: the
  pointers that became numbers, the last one first;
* `unowned`: the parts of variables that were moved out and then written through a raw
  pointer. For the variable nothing is there, so it does not drop them;
* `kept`: the temporaries of the `let` under way that live as long as its
  variables;
* `borrows`, `next_tag`: the borrows of a storage, if there are any; the next
  tag. `guarded`: the mutable references that the call under way got as arguments.
  `aliasing`: the aliasing rules are checked;
* `ge`: the types of the program; `packed`: some of them are packed; `voids`: some have no
  values. This never changes. -/
structure Mem where
  stack_slots : Array SlotState := #[]
  open_slots : List Nat := []
  slot_blocks : Array Block := #[]
  heap_cells : Array SlotState := #[]
  heap_blocks : Array Block := #[]
  static_cells : Array SlotState := #[]
  static_blocks : Array Block := #[]
  statics : List (PathId × Nat) := []
  readonly : List Nat := []
  literals : List (Bytes × Nat) := []
  functions : List (Val × Nat) := []
  padding : List ((Address × Nat) × AByte) := []
  next_address : Nat := 2 ^ 16
  exposed : List (Address × Tag) := []
  unowned : List (Address × List Member) := []
  kept : List Nat := []
  borrows : List (Address × Borrows) := []
  guarded : List (Address × Tag) := []
  next_tag : Tag := 1
  aliasing : Bool := true
  ge : Genv := default
  packed : Bool := false
  voids : Bool := false
  deriving Inhabited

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

def Mem.block (m : Mem) : Address → Option Block
  | .StackSlot n => m.slot_blocks[n]?
  | .HeapCell h => m.heap_blocks[h]?
  | .StaticCell n => m.static_blocks[n]?

def Mem.set_block (m : Mem) (a : Address) (b : Block) : Mem :=
  match a with
  | .StackSlot n => { m with slot_blocks := m.slot_blocks.setIfInBounds n b }
  | .HeapCell h => { m with heap_blocks := m.heap_blocks.setIfInBounds h b }
  | .StaticCell n => { m with static_blocks := m.static_blocks.setIfInBounds n b }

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

mutual

/-- `f` says yes to a part of the value. What it says of a part (`none`: nothing) also holds for all
that is in this part. -/
def Val.any (f : Val → Option Bool) (v : Val) : Bool :=
  match f v with
  | some b => b
  | none => match v with
    | .VTuple vs | .VCtor _ _ vs => any_of f vs
    | .VStruct _ _ fs | .VClosure _ fs => any_field_of f fs
    | .VManual v | .VMaybe v | .VRefCell _ v => v.any f
    | _ => false

def any_of (f : Val → Option Bool) : List Val → Bool
  | [] => false
  | v :: vs => v.any f || any_of f vs

def any_field_of (f : Val → Option Bool) : List (SymId × Val) → Bool
  | [] => false
  | (_, v) :: fs => v.any f || any_field_of f fs

end

/-- There is a `MaybeUninit` in the value. -/
def Val.has_maybe : Val → Bool := Val.any fun v => match v with
  | .VMaybe _ => some true
  | _ => none

/-- There are bytes in a `MaybeUninit` in the value. Outside of the memory this may be an enum with
more bytes than its variant has. In the memory it is a value, and these bytes are kept aside. -/
def Val.loose : Val → Bool := Val.any fun v => match v with
  | .VMaybe v => some (v.any fun v => match v with
    | .VRaw _ => some true
    | _ => none)
  | _ => none

/-- `RL_Store.field_value`. Not Isabelle's: a byte of a literal is a part of it
(there it is copied to a new slot). -/
def field_value : Val → Member → Option Val
  | .VTuple vs, .TupleIdx i | .VCtor _ _ vs, .TupleIdx i => vs[i]?
  | .VStruct _ _ fs, .NamedField n | .VClosure _ fs, .NamedField n => fs.lookup n
  | .VManual v, .TupleIdx 0 | .VMaybe v, .TupleIdx 0 | .VRefCell _ v, .TupleIdx 1 => some v
  | .VRefCell n _, .TupleIdx 0 => some (.VInt .Isize n)
  | _, _ => none

/-- `RL_Store.replace_field`. -/
def replace_field : Val → Member → Val → Option Val
  | .VTuple vs, .TupleIdx i, v => some (.VTuple (vs.set i v))
  | .VCtor c n vs, .TupleIdx i, v => some (.VCtor c n (vs.set i v))
  | .VStruct c n fs, .NamedField k, v => some (.VStruct c n (fs.map fun f => if f.1 = k then (f.1, v) else f))
  | .VClosure c fs, .NamedField k, v => some (.VClosure c (fs.map fun f => if f.1 = k then (f.1, v) else f))
  | .VManual _, .TupleIdx 0, v => some (.VManual v)
  | .VMaybe _, .TupleIdx 0, v => some (.VMaybe v)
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

/-- The `n` elements from `start` on of an array. -/
def elements (start n : Nat) : Val → Option Val
  | .VTuple vs => if start + n ≤ vs.length then some (.VTuple ((vs.drop start).take n)) else none
  | _ => none

/-- The number of elements of an array. -/
def array_length : Val → Option Nat
  | .VTuple vs => some vs.length
  | _ => none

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

end RustLight
