/-!
# The part of the standard library that the semantics knows

Isabelle does not have this file. A type of the library with one parameter is
`Ty.TyLib k t`, a call of a function of the library `EKind.EBuiltin f ts args`.
The paths and the signatures are in `Library/Signatures.lean`; what is written in
Rust itself (`Option`, `Vec::pop`, ...) is in `Library/Prelude.lean`.
-/

namespace RustLight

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
are in `Library/Signatures.lean`; `T` is the type argument of a call, and a receiver is
an ordinary first argument. The functions that a program cannot name are for the
part of the library that is written in Rust. -/
inductive Builtin
  -- `std::ptr` and the methods of `*const T` and `*mut T`
  | PtrNull | PtrNullMut | PtrIsNull
  | PtrAdd | PtrSub | PtrOffset | PtrOffsetFrom | PtrWrappingAdd | PtrWrappingSub
  | PtrRead | PtrWrite | PtrReplace | PtrSwap | PtrCopy | PtrCopyNonoverlapping | PtrDropInPlace
  | PtrReadUnaligned | PtrWriteUnaligned | PtrWriteBytes | PtrSwapNonoverlapping
  -- pointers as numbers, and pointers to slices
  | PtrAddr | PtrWithAddr | PtrWithoutProvenance | PtrSliceFrom | PtrSliceLen
  -- `NonNull<T>`
  | NonNullNew | NonNullFrom | NonNullFromRef | NonNullDangling | NonNullAsPtr | NonNullAsRef | NonNullAsMut
  -- `Box<T>`
  | BoxIntoRaw | BoxFromRaw | BoxLeak
  -- `[T]` and `str`
  | Len | IsEmpty
  | SliceAsPtr | SliceAsMutPtr | SliceSwap | SplitAt | SplitAtMut | SliceFromRaw | SliceFromRawMut
  -- `std::mem`
  | MemSwap | MemReplace | MemForget | MemTransmute | MemTransmuteCopy | MemZeroed
  | SizeOf | AlignOf | SizeOfVal | AlignOfVal | NeedsDrop | IsCopy
  -- the number of the variant of an enum, from 0 on
  | VariantOf
  -- integers: arithmetic modulo a power of two, whether the result is out of range, and
  -- operations on the bits
  | WrappingAdd | WrappingSub | WrappingMul | AddOverflows | SubOverflows | MulOverflows
  | SwapBytes | RotateLeft | CountOnes | LeadingZeros | TrailingZeros
  -- `std::hint`
  | UnreachableUnchecked
  -- `Cell<T>`
  | CellNew | CellGet | CellSet | CellReplace | CellSwap | CellIntoInner | CellGetMut | CellAsPtr
  -- `UnsafeCell<T>`
  | UnsafeCellNew | UnsafeCellGet | UnsafeCellGetMut | UnsafeCellIntoInner
  -- `MaybeUninit<T>`
  | UninitNew | UninitUninit | UninitZeroed | UninitWrite | UninitAsPtr | UninitAsMutPtr
  | UninitAssumeInit | UninitAssumeInitRef | UninitAssumeInitMut
  -- `ManuallyDrop<T>`
  | ManuallyDropNew | ManuallyDropIntoInner | ManuallyDropDrop | ManuallyDropTake
  -- `std::alloc`
  | LayoutNew | LayoutArray | LayoutFrom | LayoutSize | LayoutAlign | Alloc | AllocZeroed | Realloc | Dealloc
  -- `RefCell<T>`; `RefCellState`: 0, the number of `Ref`s, or minus the number of `RefMut`s.
  -- `RefParts`, `RefMutParts`: what a `Ref` or a `RefMut` leads to, and where it is counted
  | RefCellNew | RefCellBorrow | RefCellBorrowMut | RefCellIntoInner | RefCellGetMut | RefCellAsPtr | RefCellState
  | RefParts | RefMutParts | RefFrom | RefMutFrom
  -- `Rc<T>` and `Weak<T>`; `RcGetMut` and `RcLeave` want the only owner. `RcLeave`: the value has been
  -- moved out; `RcCopy`: a new block with the same bytes; `RcFromPlace`: one with the bytes of a place
  | RcStrongCount | RcWeakCount | RcPtrEq | RcAsPtr | RcIntoRaw | RcFromRaw | RcGetMut | RcLeave | RcCopy | RcFromPlace
  | RcDowngrade
  | WeakNew | WeakStrongCount | WeakUpgrade | WeakAsPtr | WeakFromRaw
  -- `Vec<T>`
  | VecNew | VecWithCapacity | VecFrom | VecFromRaw | VecLen | VecCapacity | VecReserve | VecSetLen | VecAsPtr | VecAsMutPtr
  -- `CatchUnwind f place`: runs `f`, and writes its result to the place unless it panics
  | CatchUnwind
  -- a panic with a text that is not a literal
  | PanicStr
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The functions that may only be called in an `unsafe` block or function. -/
def Builtin.is_unsafe (f : Builtin) : Bool :=
  [.PtrAdd, .PtrSub, .PtrOffset, .PtrOffsetFrom, .PtrRead, .PtrWrite, .PtrReplace, .PtrSwap, .PtrCopy,
   .PtrCopyNonoverlapping, .PtrDropInPlace, .PtrReadUnaligned, .PtrWriteUnaligned, .PtrWriteBytes,
   .PtrSwapNonoverlapping, .NonNullNew, .NonNullAsRef, .NonNullAsMut, .BoxFromRaw, .SliceFromRaw,
   .SliceFromRawMut, .MemTransmute, .MemTransmuteCopy, .MemZeroed, .UnreachableUnchecked, .UninitAssumeInit,
   .UninitAssumeInitRef, .UninitAssumeInitMut, .ManuallyDropDrop, .ManuallyDropTake, .LayoutFrom, .Alloc,
   .AllocZeroed, .Realloc, .Dealloc, .RcFromRaw, .RcGetMut, .RcLeave, .RcCopy, .RcFromPlace, .WeakUpgrade, .WeakFromRaw, .VecSetLen,
   .VecFromRaw].contains f

end RustLight
