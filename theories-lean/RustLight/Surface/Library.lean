/-!
# The part of the standard library that the semantics knows

Isabelle does not have this file. A type of the library with one parameter is
`Ty.TyLib k t`, a call of a function of the library `EKind.EBuiltin f ts args`.
The paths and the signatures are in `Elab/Library.lean`; what is written in
Rust itself (`Option`, `Vec::pop`, ...) is in `Elab/Prelude.lean`.
-/

namespace RustSource

/-- `Ref` and `RefMut` are the guards of a `RefCell`. `Layout` has no parameter;
it is written `TyLib Layout TyUnit`. -/
inductive LibTy
  | Cell | UnsafeCell | RefCell | Ref | RefMut | MaybeUninit | ManuallyDrop | NonNull | Weak | Vec | Layout
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The path of a type of the standard library. -/
def library_type_path : LibTy → List String
  | .Cell => ["std", "cell", "Cell"]
  | .UnsafeCell => ["std", "cell", "UnsafeCell"]
  | .RefCell => ["std", "cell", "RefCell"]
  | .Ref => ["std", "cell", "Ref"]
  | .RefMut => ["std", "cell", "RefMut"]
  | .MaybeUninit => ["std", "mem", "MaybeUninit"]
  | .ManuallyDrop => ["std", "mem", "ManuallyDrop"]
  | .NonNull => ["std", "ptr", "NonNull"]
  | .Weak => ["std", "rc", "Weak"]
  | .Vec => ["std", "vec", "Vec"]
  | .Layout => ["std", "alloc", "Layout"]

/-- The functions, by the module or the type they belong to. Their signatures
are in `Elab/Library.lean`; `T` is the type argument of a call, and a receiver is
an ordinary first argument. The functions that a program cannot name are for the
part of the library that is written in Rust. -/
inductive Builtin
  -- `std::ptr` and the methods of `*const T` and `*mut T`
  | PtrNull | PtrNullMut | PtrIsNull
  | PtrAdd | PtrSub | PtrOffset | PtrOffsetFrom | PtrWrappingAdd | PtrWrappingSub
  | PtrRead | PtrWrite | PtrReplace | PtrSwap | PtrCopy | PtrCopyNonoverlapping | PtrDropInPlace
  -- `NonNull<T>`
  | NonNullNew | NonNullFrom | NonNullDangling | NonNullAsPtr | NonNullAsRef | NonNullAsMut
  -- `Box<T>`
  | BoxIntoRaw | BoxFromRaw | BoxLeak
  -- `[T]` and `str`
  | Len | IsEmpty | StrLen | StrAsBytes
  | SliceAsPtr | SliceAsMutPtr | SliceSwap | SplitAt | SplitAtMut | SliceFromRaw | SliceFromRawMut
  -- `std::mem`
  | MemSwap | MemReplace | MemForget | MemDrop | MemTransmute
  -- `Cell<T>`
  | CellNew | CellGet | CellSet | CellReplace | CellSwap | CellIntoInner | CellGetMut | CellAsPtr
  -- `UnsafeCell<T>`
  | UnsafeCellNew | UnsafeCellGet | UnsafeCellGetMut | UnsafeCellIntoInner
  -- `MaybeUninit<T>`
  | UninitNew | UninitUninit | UninitWrite | UninitAsPtr | UninitAsMutPtr
  | UninitAssumeInit | UninitAssumeInitRef | UninitAssumeInitMut
  -- `ManuallyDrop<T>`
  | ManuallyDropNew | ManuallyDropIntoInner | ManuallyDropDrop | ManuallyDropTake
  -- `std::alloc`
  | LayoutNew | LayoutArray | Alloc | Dealloc
  -- `RefCell<T>`; `RefCellState`: 0, the number of readers, or -1 for a writer
  | RefCellNew | RefCellBorrow | RefCellBorrowMut | RefCellIntoInner | RefCellGetMut | RefCellState
  -- `Rc<T>` and `Weak<T>`; `RcGetMut` and `RcTake` want the only owner
  | RcStrongCount | RcWeakCount | RcPtrEq | RcAsPtr | RcIntoRaw | RcFromRaw | RcGetMut | RcTake | RcDowngrade
  | WeakNew | WeakStrongCount | WeakUpgrade
  -- `Vec<T>`
  | VecNew | VecWithCapacity | VecFrom | VecLen | VecCapacity | VecReserve | VecSetLen | VecAsPtr | VecAsMutPtr
  -- `CatchUnwind f place`: runs `f`, and writes its result to the place unless it panics
  | CatchUnwind
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The functions that may only be called in an `unsafe` block or function. -/
def Builtin.is_unsafe (f : Builtin) : Bool :=
  [.PtrAdd, .PtrSub, .PtrOffset, .PtrOffsetFrom, .PtrRead, .PtrWrite, .PtrReplace, .PtrSwap, .PtrCopy,
   .PtrCopyNonoverlapping, .PtrDropInPlace, .NonNullNew, .NonNullAsRef, .NonNullAsMut, .BoxFromRaw,
   .SliceFromRaw, .SliceFromRawMut, .MemTransmute, .UninitAssumeInit, .UninitAssumeInitRef,
   .UninitAssumeInitMut, .ManuallyDropDrop, .ManuallyDropTake, .Alloc, .Dealloc, .RcFromRaw, .RcGetMut,
   .RcTake, .WeakUpgrade, .VecSetLen].contains f

end RustSource
