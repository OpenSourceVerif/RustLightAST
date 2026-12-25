import RustLight.Elab.Instances

/-!
# Values

`theories/semantics/RL_Values.thy`. A value is a tree, not bytes: it has no
layout, no size and no numeric address.

Not in Isabelle:

* a pointer has a tag, for the aliasing rules (`Borrows.lean`), and may point to
  a part of an array;
* `VPtr`, `VAddr`, `VManual` for the code that works on memory directly, and
  `VRefCell`, `VGuard`, `VWeak`, `VVec` for types of the standard library;
* a struct or an enum carries its type arguments, by which the `Drop`
  implementation is found.
-/

namespace RustSource
open RustLight (IntTy)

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

/-- `RL_Values.place`: an address, and a path into the value there. With
`elems = some (start, n)` it stands for the `n` elements from `start` on of the
array that the path leads to: the target of a slice. -/
structure Pointer where
  root : Address
  path : List Member := []
  elems : Option (Nat × Nat) := none
  tag : Tag := 0
  deriving Repr, DecidableEq, Inhabited

/-- `RL_Store.subplace`. -/
def Pointer.sub (p : Pointer) (f : Member) : Pointer := { p with path := p.path ++ [f] }

/-! ## Types -/

mutual

/-- Two types that are the same get the same tree: without lifetimes, and
without the path as it was written. -/
def canon_ty : Ty → Ty
  | .TyRef _ m t => .TyRef none m (canon_ty t)
  | .TyBox t => .TyBox (canon_ty t)
  | .TyRc t => .TyRc (canon_ty t)
  | .TyPhantom t => .TyPhantom (canon_ty t)
  | .TySlice t => .TySlice (canon_ty t)
  | .TyArray t n => .TyArray (canon_ty t) n
  | .TyTuple ts => .TyTuple (canon_tys ts)
  | .TyDynFn ts t => .TyDynFn (canon_tys ts) (canon_ty t)
  | .TyPtr m t => .TyPtr m (canon_ty t)
  | .TyLib k t => .TyLib k (canon_ty t)
  | .TyAdt p ts => .TyAdt ⟨p.resolved_path.getD p.written_path, p.resolved_path⟩ (canon_tys ts)
  | t => t

def canon_tys : List Ty → List Ty
  | [] => []
  | t :: ts => canon_ty t :: canon_tys ts

end

/-! ## Values -/

/-- A function: declared, or the method of an implementation. `blocks` are the
functions of the blocks around a function that is declared in one. The path of
a constructor stands for the function that applies it. -/
inductive FnKey
  | Fn (p : PathId) (ts : List Ty) (blocks : List (PathId × List (SymId × FnDecl)))
  | Method (tr : TraitId) (t : Ty) (n : SymId) (ts : List Ty)
  deriving Repr, BEq, Inhabited

/-- `RL_Values.closure_code`. `borrowed`: the captures that are references to
the captured place. `mode`: the body gets the closure by `&` or `&mut`, or takes
it (`none`). `copy`: the closure is `Copy`. -/
structure ClosureCode where
  module : PathId
  theta : TyContext
  self : Option Ty
  blocks : List (PathId × List (SymId × FnDecl))
  borrowed : List Nat
  mode : Option Mut
  copy : Bool
  params : List (Pat × Ty)
  body : Expr
  deriving Repr, BEq, Inhabited

/-- A struct or an enum, by its path and its type arguments. -/
structure AdtId where
  path : PathId
  args : List Ty := []
  deriving Repr, BEq, Inhabited

/-- `RL_Values.rval`.

* `VStr` is a string or byte string literal. It stands for the reference and
  for what it refers to;
* `VTuple` is a tuple, an array, or a `Cell` with its content;
* `VCtor` is a tuple struct or a variant with positional fields, `VStruct` a
  struct or a variant with named fields, by the path of its constructor;
* `VBox` has a tag, since a box may be made from a raw pointer;
* `VPtr` is a raw pointer, `VAddr` one that is only an address, like null;
* `VManual` is a `ManuallyDrop` or a `MaybeUninit`: what is in it is not dropped,
  and may be a hole;
* `VRefCell` is a `RefCell` with the state of its borrows, the number of `Ref`s
  or -1; `VGuard` is a `Ref` or a `RefMut` for the `RefCell` at a place;
* `VWeak` is a `Weak`, `VVec h n` a `Vec` of `n` elements in the cell `h`, whose
  value has as many elements as there is capacity;
* `VHole` marks a part of a value that has been moved out or never written. It is
  not a value of the language: no read returns one (`intact`). -/
inductive Val
  | VUnit
  | VBool (b : Bool)
  | VInt (t : IntTy) (n : Int)
  | VStr (bs : Bytes)
  | VTuple (vs : List Val)
  | VCtor (adt : AdtId) (n : SymId) (vs : List Val)
  | VStruct (adt : AdtId) (ctor : PathId) (fs : List (SymId × Val))
  | VRef (m : Mut) (p : Pointer)
  | VBox (h : Nat) (tag : Tag)
  | VRc (h : Nat)
  | VFunction (f : FnKey)
  | VClosure (code : ClosureCode) (captures : List (SymId × Val))
  | VPtr (p : Pointer)
  | VAddr (n : Nat)
  | VManual (v : Val)
  | VRefCell (state : Int) (v : Val)
  | VGuard (m : Mut) (p : Pointer)
  | VWeak (h : Nat)
  | VVec (h n : Nat)
  | VHole
  deriving Repr, BEq, Inhabited

mutual

/-- `RL_Values.intact`: nothing has been moved out of the value. -/
def intact : Val → Bool
  | .VTuple vs | .VCtor _ _ vs => intacts vs
  | .VStruct _ _ fs | .VClosure _ fs => intact_fields fs
  | .VRefCell _ v => intact v
  | .VHole => false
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
  | .VFunction _ => true
  | .VClosure code _ => code.copy
  | _ => false

end RustSource
