import RustLight.Elab.Instances

/-!
# Values

`theories/semantics/RL_Values.thy`. A value is a tree, not bytes. Where a program
looks at the bytes, they are made from the tree (`Bytes.lean`).

Not in Isabelle:

* a pointer has a tag, for the aliasing rules (`Borrows.lean`), may point to
  a part of an array, and may see the storage as a value of another type;
* `VPtr`, `VAddr`, `VManual`, `VMaybe`, `VUnion`, `VRaw` for the code that works on memory
  directly, and `VRefCell`, `VGuard`, `VWeak`, `VVec` for types of the standard
  library;
* a struct or an enum carries its type arguments, by which the `Drop`
  implementation is found.
-/

namespace RustLight

/-! ## Addresses -/

/-- `RL_Values.address`: a slot of the stack or a cell of the heap; and the cell
of a `static` or of a constant that is borrowed. -/
inductive Address
  | StackSlot (n : Nat)
  | HeapCell (h : Nat)
  | StaticCell (n : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- The name of a borrow; 0 is the owner of the storage. -/
abbrev Tag := Nat

/-- The bytes of a storage from `offset` on, seen as a value of type `ty`. The offset
may be outside of the storage; then nothing can be accessed. -/
structure View where
  offset : Int
  ty : Ty
  deriving Repr, BEq, Inhabited

/-- `RL_Values.place`: an address, and a path into the value there. With
`elems = some (start, n)` it stands for the `n` elements from `start` on of the
array that the path leads to: the target of a slice.

A pointer that was cast may lead to bytes that are not a part of the value. Then the
path begins at the `view`. A pointer to a part never has a view, so there is one
form for each target.

`misaligned`: the address is not a multiple of the alignment, so the target may not
be accessed. This is only said of a place, not of a pointer value.

`variants`: the variants of enums that the path goes into, each with the length of the path
to the enum. If one of them has another variant now, the pointer leads to the same bytes as
before, which are not at this path any more (`Mem.same_bytes`). -/
structure Pointer where
  root : Address
  view : Option View := none
  path : List Member := []
  elems : Option (Nat × Nat) := none
  tag : Tag := 0
  misaligned : Bool := false
  variants : List (Nat × SymId) := []
  deriving Repr, BEq, Inhabited

/-- `RL_Store.subplace`. -/
def Pointer.sub (p : Pointer) (f : Member) : Pointer := { p with path := p.path ++ [f] }

/-- The place of an enum, to go to the fields of its variant `n`. -/
def Pointer.enter (p : Pointer) (n : SymId) : Pointer := { p with variants := (p.path.length, n) :: p.variants }

/-- An array of `n` elements as the target of a slice. -/
def Pointer.all_elements (p : Pointer) (n : Nat) : Pointer := { p with elems := p.elems.getD (0, n) }

/-- The first `n` elements of the target of a slice. Where the storage has another type, what lies
behind them is no part of the target. -/
def Pointer.take (p : Pointer) (n : Nat) : Pointer :=
  match p.view, p.path, p.elems with
  | some ⟨o, .TyArray u _⟩, [], some (0, _) => { p with view := some ⟨o, .TyArray u n⟩, elems := some (0, n) }
  | _, _, some (start, _) => { p with elems := some (start, n) }
  | _, _, none => p

/-! ## Values -/

/-- A struct, an enum or a union, by its path and its type arguments. -/
structure AdtId where
  path : PathId
  args : List Ty := []
  deriving Repr, BEq, Inhabited

/-- The struct, enum or union that a type is. -/
def adt_of : Ty → Option AdtId
  | .TyAdt p ts => p.resolved_path.map (⟨·, canon_tys ts⟩)
  | _ => none

mutual

/-- `RL_Values.rval`.

* `VTuple` is a tuple, an array, or a `Cell` with its content;
* `VCtor` is a tuple struct or a variant with positional fields, `VStruct` a
  struct or a variant with named fields, by the path of its constructor;
* `VBox` has a pointer, since a box may be made from a raw pointer;
* `VPtr` is a raw pointer, `VAddr` one that is only an address, like null, with the length
  if it is one to a slice. `exposed`: it was made from a number, so it may stand for a pointer
  that became a number before, once it has the address of its storage;
* `VManual` is a `ManuallyDrop`: what is in it is not dropped. `VMaybe` is a `MaybeUninit`,
  where it may be a hole, too, or bytes that are no value;
* `VUnion` is a union, by its bytes;
* `VRefCell` is a `RefCell` with the state of its borrows, the number of `Ref`s
  or minus the number of `RefMut`s; `VGuard m p c` is a `Ref` or a `RefMut`: `p` is what it leads
  to, the value of the `RefCell` or a part of it, and `c` the place of that number;
* `VRc` is an `Rc`, by the place of the value; `VWeak` a `Weak`, by the cell. `VVec p n` is a `Vec` of
  `n` elements, where `p` leads to all elements that there is capacity for, as a slice;
* `VHole` marks a part of a value that has been moved out or never written, `VRaw`
  bytes that are no value of the type of the place. They are not values of the
  language: no read returns one (`intact`). -/
inductive Val
  | VUnit
  | VBool (b : Bool)
  | VInt (t : IntTy) (n : Int)
  | VTuple (vs : List Val)
  | VCtor (adt : AdtId) (n : SymId) (vs : List Val)
  | VStruct (adt : AdtId) (ctor : PathId) (fs : List (SymId × Val))
  | VRef (m : Mut) (p : Pointer)
  | VBox (p : Pointer)
  | VRc (p : Pointer)
  | VFunction (f : FnKey)
  | VClosure (code : ClosureCode) (captures : List (SymId × Val))
  | VPtr (p : Pointer)
  | VAddr (n : Nat) (length : Option Nat := none) (exposed : Bool := false)
  | VManual (v : Val)
  | VMaybe (v : Val)
  | VRefCell (state : Int) (v : Val)
  | VGuard (m : Mut) (p c : Pointer)
  | VWeak (h : Nat)
  | VVec (p : Pointer) (n : Nat)
  | VUnion (adt : AdtId) (bs : List AByte)
  | VRaw (bs : List AByte)
  | VHole

/-- A byte of memory. `Part v i` is the byte `i` of a value `v` that is not a number,
like a pointer: so a copy of all its bytes is the same pointer, with its tag. -/
inductive AByte
  | Uninit
  | Byte (b : UInt8)
  | Part (v : Val) (i : Nat)

end

deriving instance Repr, BEq, Inhabited for Val, AByte

mutual

/-- `RL_Values.intact`: nothing has been moved out of the value. -/
def intact : Val → Bool
  | .VTuple vs | .VCtor _ _ vs => intacts vs
  | .VStruct _ _ fs | .VClosure _ fs => intact_fields fs
  | .VRefCell _ v | .VManual v => intact v
  | .VHole | .VRaw _ => false
  | _ => true

def intacts : List Val → Bool
  | [] => true
  | v :: vs => intact v && intacts vs

def intact_fields : List (SymId × Val) → Bool
  | [] => true
  | (_, v) :: fs => intact v && intact_fields fs

end

/-- `RL_Execute.callable_copy`. -/
def callable_copy : Val → Bool
  | .VFunction _ | .VPtr _ | .VAddr .. | .VRef .Shared _ => true
  | .VClosure code _ => code.copy
  | _ => false

end RustLight
