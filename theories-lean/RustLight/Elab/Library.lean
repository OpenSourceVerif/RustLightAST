import RustLight.Surface.Syntax

/-!
# The functions of the standard library

Isabelle does not have this file. The table gives the path and the signature of
each `Builtin`. A path is written without `std`; the methods of a type that has
no path are under a name of ours: `const_ptr`, `mut_ptr`, `slice`, `str`.
What can be written in Rust is in `Elab/Prelude.lean`.
-/

namespace RustSource
open RustLight (IntTy)

/-- What a call becomes: a `Builtin`, a cast, an operator, or `clone`. -/
inductive LibCall
  | Call (f : Builtin)
  | Cast
  | Operator (op : Bop)
  | Clone
  | NewBox
  | NewRc
  deriving Repr, BEq, DecidableEq

/-- A function of the library. In the types, `TyVar 0` and `TyVar 1` are its type
parameters `T` and `U`, and an argument `TyInfer` may have any type. `method`: the
first argument may be a receiver. -/
structure LibFn where
  path : List String
  call : LibCall
  args : List Ty
  ret : Ty
  method : Bool := false

namespace Library

def T : Ty := .TyVar 0
def U : Ty := .TyVar 1
def cref (t : Ty) : Ty := .TyRef none .Shared t
def mref (t : Ty) : Ty := .TyRef none .Mut t
def cptr (t : Ty) : Ty := .TyPtr .Shared t
def mptr (t : Ty) : Ty := .TyPtr .Mut t
def usize : Ty := .TyInt .Usize
def isize : Ty := .TyInt .Isize
def layout : Ty := .TyLib .Layout .TyUnit

/-- `f path args ret` is a function, `m path args ret` a method. -/
def f (path : String) (g : Builtin) (args : List Ty) (ret : Ty := .TyUnit) : LibFn :=
  ⟨path.splitOn "::", .Call g, args, ret, false⟩

def m (path : String) (g : Builtin) (args : List Ty) (ret : Ty := .TyUnit) : LibFn :=
  ⟨path.splitOn "::", .Call g, args, ret, true⟩

/-- The methods of both raw pointer types. -/
def pointer_methods (name : String) (p : Ty → Ty) : List LibFn :=
  [m s!"{name}::is_null" .PtrIsNull [p T] .TyBool,
   m s!"{name}::add" .PtrAdd [p T, usize] (p T),
   m s!"{name}::sub" .PtrSub [p T, usize] (p T),
   m s!"{name}::offset" .PtrOffset [p T, isize] (p T),
   m s!"{name}::wrapping_add" .PtrWrappingAdd [p T, usize] (p T),
   m s!"{name}::wrapping_sub" .PtrWrappingSub [p T, usize] (p T),
   m s!"{name}::offset_from" .PtrOffsetFrom [p T, cptr T] isize,
   m s!"{name}::read" .PtrRead [p T] T,
   ⟨[name, "cast"], .Cast, [p T], p U, true⟩]

def functions : List LibFn :=
  [f "ptr::null" .PtrNull [] (cptr T),
   f "ptr::null_mut" .PtrNullMut [] (mptr T),
   f "ptr::read" .PtrRead [cptr T] T,
   f "ptr::write" .PtrWrite [mptr T, T],
   f "ptr::replace" .PtrReplace [mptr T, T] T,
   f "ptr::swap" .PtrSwap [mptr T, mptr T],
   f "ptr::copy" .PtrCopy [cptr T, mptr T, usize],
   f "ptr::copy_nonoverlapping" .PtrCopyNonoverlapping [cptr T, mptr T, usize],
   f "ptr::drop_in_place" .PtrDropInPlace [mptr T],
   ⟨["ptr", "eq"], .Operator .OpEq, [cptr T, cptr T], .TyBool, false⟩] ++
  pointer_methods "const_ptr" cptr ++ pointer_methods "mut_ptr" mptr ++
  [⟨["const_ptr", "cast_mut"], .Cast, [cptr T], mptr T, true⟩,
   ⟨["mut_ptr", "cast_const"], .Cast, [mptr T], cptr T, true⟩,
   m "mut_ptr::write" .PtrWrite [mptr T, T],
   m "mut_ptr::replace" .PtrReplace [mptr T, T] T,
   m "mut_ptr::swap" .PtrSwap [mptr T, mptr T],
   m "mut_ptr::drop_in_place" .PtrDropInPlace [mptr T],
   f "ptr::NonNull::new_unchecked" .NonNullNew [mptr T] (.TyLib .NonNull T),
   f "ptr::NonNull::from" .NonNullFrom [mref T] (.TyLib .NonNull T),
   f "ptr::NonNull::dangling" .NonNullDangling [] (.TyLib .NonNull T),
   m "ptr::NonNull::as_ptr" .NonNullAsPtr [.TyLib .NonNull T] (mptr T),
   m "ptr::NonNull::as_ref" .NonNullAsRef [cref (.TyLib .NonNull T)] (cref T),
   m "ptr::NonNull::as_mut" .NonNullAsMut [mref (.TyLib .NonNull T)] (mref T),
   ⟨["boxed", "Box", "new"], .NewBox, [T], .TyBox T, false⟩,
   f "boxed::Box::into_raw" .BoxIntoRaw [.TyBox T] (mptr T),
   f "boxed::Box::from_raw" .BoxFromRaw [mptr T] (.TyBox T),
   f "boxed::Box::leak" .BoxLeak [.TyBox T] (mref T),
   m "slice::len" .Len [cref (.TySlice T)] usize,
   m "slice::is_empty" .IsEmpty [cref (.TySlice T)] .TyBool,
   m "slice::as_ptr" .SliceAsPtr [cref (.TySlice T)] (cptr T),
   m "slice::as_mut_ptr" .SliceAsMutPtr [mref (.TySlice T)] (mptr T),
   m "slice::swap" .SliceSwap [mref (.TySlice T), usize, usize],
   m "slice::split_at" .SplitAt [cref (.TySlice T), usize] (.TyTuple [cref (.TySlice T), cref (.TySlice T)]),
   m "slice::split_at_mut" .SplitAtMut [mref (.TySlice T), usize] (.TyTuple [mref (.TySlice T), mref (.TySlice T)]),
   f "slice::from_raw_parts" .SliceFromRaw [cptr T, usize] (cref (.TySlice T)),
   f "slice::from_raw_parts_mut" .SliceFromRawMut [mptr T, usize] (mref (.TySlice T)),
   m "str::len" .StrLen [cref .TyStr] usize,
   m "str::as_bytes" .StrAsBytes [cref .TyStr] (cref (.TySlice (.TyInt .U8))),
   f "mem::swap" .MemSwap [mref T, mref T],
   f "mem::replace" .MemReplace [mref T, T] T,
   f "mem::forget" .MemForget [T],
   f "mem::drop" .MemDrop [T],
   f "mem::transmute" .MemTransmute [T] U,
   f "cell::Cell::new" .CellNew [T] (.TyLib .Cell T),
   m "cell::Cell::get" .CellGet [cref (.TyLib .Cell T)] T,
   m "cell::Cell::set" .CellSet [cref (.TyLib .Cell T), T],
   m "cell::Cell::replace" .CellReplace [cref (.TyLib .Cell T), T] T,
   m "cell::Cell::swap" .CellSwap [cref (.TyLib .Cell T), cref (.TyLib .Cell T)],
   m "cell::Cell::into_inner" .CellIntoInner [.TyLib .Cell T] T,
   m "cell::Cell::get_mut" .CellGetMut [mref (.TyLib .Cell T)] (mref T),
   m "cell::Cell::as_ptr" .CellAsPtr [cref (.TyLib .Cell T)] (mptr T),
   f "cell::UnsafeCell::new" .UnsafeCellNew [T] (.TyLib .UnsafeCell T),
   m "cell::UnsafeCell::get" .UnsafeCellGet [cref (.TyLib .UnsafeCell T)] (mptr T),
   m "cell::UnsafeCell::get_mut" .UnsafeCellGetMut [mref (.TyLib .UnsafeCell T)] (mref T),
   m "cell::UnsafeCell::into_inner" .UnsafeCellIntoInner [.TyLib .UnsafeCell T] T,
   f "mem::MaybeUninit::new" .UninitNew [T] (.TyLib .MaybeUninit T),
   f "mem::MaybeUninit::uninit" .UninitUninit [] (.TyLib .MaybeUninit T),
   m "mem::MaybeUninit::write" .UninitWrite [mref (.TyLib .MaybeUninit T), T] (mref T),
   m "mem::MaybeUninit::as_ptr" .UninitAsPtr [cref (.TyLib .MaybeUninit T)] (cptr T),
   m "mem::MaybeUninit::as_mut_ptr" .UninitAsMutPtr [mref (.TyLib .MaybeUninit T)] (mptr T),
   m "mem::MaybeUninit::assume_init" .UninitAssumeInit [.TyLib .MaybeUninit T] T,
   m "mem::MaybeUninit::assume_init_ref" .UninitAssumeInitRef [cref (.TyLib .MaybeUninit T)] (cref T),
   m "mem::MaybeUninit::assume_init_mut" .UninitAssumeInitMut [mref (.TyLib .MaybeUninit T)] (mref T),
   f "mem::ManuallyDrop::new" .ManuallyDropNew [T] (.TyLib .ManuallyDrop T),
   f "mem::ManuallyDrop::into_inner" .ManuallyDropIntoInner [.TyLib .ManuallyDrop T] T,
   f "mem::ManuallyDrop::drop" .ManuallyDropDrop [mref (.TyLib .ManuallyDrop T)],
   f "mem::ManuallyDrop::take" .ManuallyDropTake [mref (.TyLib .ManuallyDrop T)] T,
   f "alloc::Layout::new" .LayoutNew [] layout,
   f "alloc::Layout::array" .LayoutArray [usize] layout,
   f "alloc::alloc" .Alloc [layout] (mptr (.TyInt .U8)),
   f "alloc::dealloc" .Dealloc [mptr (.TyInt .U8), layout],
   f "cell::RefCell::new" .RefCellNew [T] (.TyLib .RefCell T),
   m "cell::RefCell::borrow" .RefCellBorrow [cref (.TyLib .RefCell T)] (.TyLib .Ref T),
   m "cell::RefCell::borrow_mut" .RefCellBorrowMut [cref (.TyLib .RefCell T)] (.TyLib .RefMut T),
   m "cell::RefCell::into_inner" .RefCellIntoInner [.TyLib .RefCell T] T,
   m "cell::RefCell::get_mut" .RefCellGetMut [mref (.TyLib .RefCell T)] (mref T),
   f "intrinsics::ref_cell_state" .RefCellState [cref (.TyLib .RefCell T)] isize,
   ⟨["rc", "Rc", "new"], .NewRc, [T], .TyRc T, false⟩,
   f "rc::Rc::strong_count" .RcStrongCount [cref (.TyRc T)] usize,
   f "rc::Rc::weak_count" .RcWeakCount [cref (.TyRc T)] usize,
   f "rc::Rc::ptr_eq" .RcPtrEq [cref (.TyRc T), cref (.TyRc T)] .TyBool,
   f "rc::Rc::as_ptr" .RcAsPtr [cref (.TyRc T)] (cptr T),
   f "rc::Rc::into_raw" .RcIntoRaw [.TyRc T] (cptr T),
   f "rc::Rc::from_raw" .RcFromRaw [cptr T] (.TyRc T),
   f "intrinsics::rc_get_mut" .RcGetMut [mref (.TyRc T)] (mref T),
   f "intrinsics::rc_take" .RcTake [.TyRc T] T,
   f "rc::Rc::downgrade" .RcDowngrade [cref (.TyRc T)] (.TyLib .Weak T),
   f "rc::Weak::new" .WeakNew [] (.TyLib .Weak T),
   m "rc::Weak::strong_count" .WeakStrongCount [cref (.TyLib .Weak T)] usize,
   f "intrinsics::weak_upgrade" .WeakUpgrade [cref (.TyLib .Weak T)] (.TyRc T),
   f "intrinsics::catch_unwind" .CatchUnwind [.TyDynFn [] T, mref (.TyLib .MaybeUninit T)] .TyBool,
   f "vec::Vec::new" .VecNew [] (.TyLib .Vec T),
   f "vec::Vec::with_capacity" .VecWithCapacity [usize] (.TyLib .Vec T),
   f "vec::Vec::from" .VecFrom [.TyInfer] (.TyLib .Vec T),
   m "vec::Vec::len" .VecLen [cref (.TyLib .Vec T)] usize,
   m "vec::Vec::capacity" .VecCapacity [cref (.TyLib .Vec T)] usize,
   m "vec::Vec::reserve" .VecReserve [mref (.TyLib .Vec T), usize],
   m "vec::Vec::set_len" .VecSetLen [mref (.TyLib .Vec T), usize],
   m "vec::Vec::as_ptr" .VecAsPtr [cref (.TyLib .Vec T)] (cptr T),
   m "vec::Vec::as_mut_ptr" .VecAsMutPtr [mref (.TyLib .Vec T)] (mptr T)] ++
  [["boxed", "Box"], ["rc", "Rc"], ["rc", "Weak"], ["clone", "Clone"]].map fun p =>
    ⟨p ++ ["clone"], .Clone, [.TyInfer], .TyUnit, false⟩

end Library

def library_function (path : List String) : Option LibFn := Library.functions.find? (·.path == path)

/-- The number of type parameters of a function of the library. -/
def LibFn.arity (g : LibFn) : Nat :=
  match g.call, g.path.getLastD "" with
  | .Cast, "cast" | .Call .MemTransmute, _ => 2
  | .Call .Alloc, _ | .Call .Dealloc, _ | .Call .StrLen, _ | .Call .StrAsBytes, _ => 0
  | _, _ => 1

end RustSource
