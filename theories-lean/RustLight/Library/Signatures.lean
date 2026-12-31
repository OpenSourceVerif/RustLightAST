import RustLight.Syntax.AST

/-!
# The functions of the standard library

Isabelle does not have this file. The table gives the path and the signature of
each `Builtin`. A path is written without `std`; the methods of a type that has
no path are under a name of ours: `const_ptr`, `mut_ptr`, `slice`, `str`, and `int` for
all types of integers.
What can be written in Rust is in `Library/Prelude.lean`.
-/

namespace RustLight

/-- What a call becomes: a `Builtin`, a cast, an operator, or `clone`. `Same` is its
argument: `AssertUnwindSafe` is a struct in Rust, but one that is only made to be called. -/
inductive LibCall
  | Call (f : Builtin)
  | Cast
  | Operator (op : Bop)
  | Clone
  | NewBox
  | NewRc
  | Same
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
def u8 : Ty := .TyInt .U8
def u32 : Ty := .TyInt .U32
def slice (t : Ty) : Ty := .TySlice t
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
   m s!"{name}::wrapping_offset" .PtrWrappingAdd [p T, isize] (p T),
   m s!"{name}::offset_from" .PtrOffsetFrom [p T, cptr T] isize,
   m s!"{name}::read" .PtrRead [p T] T,
   m s!"{name}::read_volatile" .PtrRead [p T] T,
   m s!"{name}::read_unaligned" .PtrReadUnaligned [p T] T,
   m s!"{name}::copy_to" .PtrCopy [p T, mptr T, usize],
   m s!"{name}::copy_to_nonoverlapping" .PtrCopyNonoverlapping [p T, mptr T, usize],
   m s!"{name}::addr" .PtrAddr [p T] usize,
   m s!"{name}::with_addr" .PtrWithAddr [p T, usize] (p T),
   m s!"{name}::len" .PtrSliceLen [p (slice T)] usize,
   ⟨[name, "expose_provenance"], .Cast, [p T], usize, true⟩,
   ⟨[name, "cast"], .Cast, [p T], p U, true⟩]

/-- The methods of integers. -/
def integer_methods : List LibFn :=
  let binary := fun name g => m s!"int::{name}" g [T, T] T
  let count := fun name g => m s!"int::{name}" g [T] u32
  [binary "wrapping_add" .WrappingAdd, binary "wrapping_sub" .WrappingSub, binary "wrapping_mul" .WrappingMul,
   m "int::swap_bytes" .SwapBytes [T] T, m "int::rotate_left" .RotateLeft [T, u32] T,
   count "count_ones" .CountOnes, count "leading_zeros" .LeadingZeros, count "trailing_zeros" .TrailingZeros,
   f "intrinsics::add_overflows" .AddOverflows [T, T] .TyBool,
   f "intrinsics::sub_overflows" .SubOverflows [T, T] .TyBool,
   f "intrinsics::mul_overflows" .MulOverflows [T, T] .TyBool]

def functions : List LibFn :=
  [f "ptr::null" .PtrNull [] (cptr T),
   f "ptr::null_mut" .PtrNullMut [] (mptr T),
   f "ptr::read" .PtrRead [cptr T] T,
   f "ptr::read_volatile" .PtrRead [cptr T] T,
   f "ptr::read_unaligned" .PtrReadUnaligned [cptr T] T,
   f "ptr::write" .PtrWrite [mptr T, T],
   f "ptr::write_volatile" .PtrWrite [mptr T, T],
   f "ptr::write_unaligned" .PtrWriteUnaligned [mptr T, T],
   f "ptr::write_bytes" .PtrWriteBytes [mptr T, u8, usize],
   f "ptr::replace" .PtrReplace [mptr T, T] T,
   f "ptr::swap" .PtrSwap [mptr T, mptr T],
   f "ptr::copy" .PtrCopy [cptr T, mptr T, usize],
   f "ptr::copy_nonoverlapping" .PtrCopyNonoverlapping [cptr T, mptr T, usize],
   f "ptr::swap_nonoverlapping" .PtrSwapNonoverlapping [mptr T, mptr T, usize],
   f "ptr::drop_in_place" .PtrDropInPlace [mptr T],
   f "ptr::without_provenance" .PtrWithoutProvenance [usize] (cptr T),
   f "ptr::slice_from_raw_parts" .PtrSliceFrom [cptr T, usize] (cptr (slice T)),
   ⟨["ptr", "eq"], .Operator .OpEq, [cptr T, cptr T], .TyBool, false⟩] ++
  pointer_methods "const_ptr" cptr ++ pointer_methods "mut_ptr" mptr ++ integer_methods ++
  [⟨["const_ptr", "cast_mut"], .Cast, [cptr T], mptr T, true⟩,
   ⟨["mut_ptr", "cast_const"], .Cast, [mptr T], cptr T, true⟩,
   m "mut_ptr::write" .PtrWrite [mptr T, T],
   m "mut_ptr::write_volatile" .PtrWrite [mptr T, T],
   m "mut_ptr::write_unaligned" .PtrWriteUnaligned [mptr T, T],
   m "mut_ptr::write_bytes" .PtrWriteBytes [mptr T, u8, usize],
   m "mut_ptr::replace" .PtrReplace [mptr T, T] T,
   m "mut_ptr::swap" .PtrSwap [mptr T, mptr T],
   m "mut_ptr::drop_in_place" .PtrDropInPlace [mptr T],
   f "ptr::NonNull::new_unchecked" .NonNullNew [mptr T] (.TyLib .NonNull T),
   f "ptr::NonNull::from" .NonNullFrom [mref T] (.TyLib .NonNull T),
   f "ptr::NonNull::from_ref" .NonNullFromRef [cref T] (.TyLib .NonNull T),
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
   f "mem::swap" .MemSwap [mref T, mref T],
   f "mem::replace" .MemReplace [mref T, T] T,
   f "mem::forget" .MemForget [T],
   f "mem::transmute" .MemTransmute [T] U,
   f "mem::transmute_copy" .MemTransmuteCopy [cref T] U,
   f "mem::zeroed" .MemZeroed [] T,
   f "mem::size_of" .SizeOf [] usize,
   f "mem::align_of" .AlignOf [] usize,
   f "mem::size_of_val" .SizeOfVal [cref T] usize,
   f "mem::align_of_val" .AlignOfVal [cref T] usize,
   f "mem::needs_drop" .NeedsDrop [] .TyBool,
   f "hint::unreachable_unchecked" .UnreachableUnchecked [] .TyNever,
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
   f "mem::MaybeUninit::zeroed" .UninitZeroed [] (.TyLib .MaybeUninit T),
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
   f "intrinsics::layout_of_array" .LayoutArray [usize] layout,
   f "alloc::Layout::from_size_align_unchecked" .LayoutFrom [usize, usize] layout,
   m "alloc::Layout::size" .LayoutSize [cref layout] usize,
   m "alloc::Layout::align" .LayoutAlign [cref layout] usize,
   f "alloc::alloc" .Alloc [layout] (mptr u8),
   f "alloc::alloc_zeroed" .AllocZeroed [layout] (mptr u8),
   f "alloc::realloc" .Realloc [mptr u8, layout, usize] (mptr u8),
   f "alloc::dealloc" .Dealloc [mptr u8, layout],
   f "cell::RefCell::new" .RefCellNew [T] (.TyLib .RefCell T),
   m "cell::RefCell::borrow" .RefCellBorrow [cref (.TyLib .RefCell T)] (.TyLib .Ref T),
   m "cell::RefCell::borrow_mut" .RefCellBorrowMut [cref (.TyLib .RefCell T)] (.TyLib .RefMut T),
   m "cell::RefCell::into_inner" .RefCellIntoInner [.TyLib .RefCell T] T,
   m "cell::RefCell::get_mut" .RefCellGetMut [mref (.TyLib .RefCell T)] (mref T),
   m "cell::RefCell::as_ptr" .RefCellAsPtr [cref (.TyLib .RefCell T)] (mptr T),
   f "intrinsics::ref_cell_state" .RefCellState [cref (.TyLib .RefCell T)] isize,
   f "intrinsics::ref_parts" .RefParts [cref (.TyLib .Ref T)] (.TyTuple [mptr T, mptr isize]),
   f "intrinsics::ref_mut_parts" .RefMutParts [cref (.TyLib .RefMut T)] (.TyTuple [mptr T, mptr isize]),
   f "intrinsics::ref_from_parts" .RefFrom [cptr T, mptr isize] (.TyLib .Ref T),
   f "intrinsics::ref_mut_from_parts" .RefMutFrom [mptr T, mptr isize] (.TyLib .RefMut T),
   ⟨["rc", "Rc", "new"], .NewRc, [T], .TyRc T, false⟩,
   f "rc::Rc::strong_count" .RcStrongCount [cref (.TyRc T)] usize,
   f "rc::Rc::weak_count" .RcWeakCount [cref (.TyRc T)] usize,
   f "rc::Rc::ptr_eq" .RcPtrEq [cref (.TyRc T), cref (.TyRc T)] .TyBool,
   f "rc::Rc::as_ptr" .RcAsPtr [cref (.TyRc T)] (cptr T),
   f "rc::Rc::into_raw" .RcIntoRaw [.TyRc T] (cptr T),
   f "rc::Rc::from_raw" .RcFromRaw [cptr T] (.TyRc T),
   f "intrinsics::rc_get_mut" .RcGetMut [mref (.TyRc T)] (mref T),
   f "intrinsics::rc_leave" .RcLeave [.TyRc T] .TyUnit,
   f "intrinsics::rc_copy" .RcCopy [cref (.TyRc T)] (.TyRc T),
   f "intrinsics::rc_from_place" .RcFromPlace [cptr T] (.TyRc T),
   f "intrinsics::is_copy" .IsCopy [] .TyBool,
   f "intrinsics::variant_of" .VariantOf [cref T] isize,
   f "rc::Rc::downgrade" .RcDowngrade [cref (.TyRc T)] (.TyLib .Weak T),
   f "rc::Weak::new" .WeakNew [] (.TyLib .Weak T),
   m "rc::Weak::as_ptr" .WeakAsPtr [cref (.TyLib .Weak T)] (cptr T),
   f "rc::Weak::from_raw" .WeakFromRaw [cptr T] (.TyLib .Weak T),
   m "rc::Weak::strong_count" .WeakStrongCount [cref (.TyLib .Weak T)] usize,
   f "intrinsics::weak_upgrade" .WeakUpgrade [cref (.TyLib .Weak T)] (.TyRc T),
   f "intrinsics::catch_unwind" .CatchUnwind [.TyDynFn [] T, mref (.TyLib .MaybeUninit T)] .TyBool,
   f "intrinsics::panic_str" .PanicStr [cref .TyStr] .TyNever,
   ⟨["panic", "AssertUnwindSafe"], .Same, [T], T, false⟩,
   f "vec::Vec::new" .VecNew [] (.TyLib .Vec T),
   f "vec::Vec::with_capacity" .VecWithCapacity [usize] (.TyLib .Vec T),
   f "vec::Vec::from_raw_parts" .VecFromRaw [mptr T, usize, usize] (.TyLib .Vec T),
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
  | .Cast, "cast" | .Call .MemTransmute, _ | .Call .MemTransmuteCopy, _ => 2
  | .Call c, _ => if [.Alloc, .AllocZeroed, .Realloc, .Dealloc, .LayoutFrom, .LayoutSize, .LayoutAlign,
      .UnreachableUnchecked, .PanicStr].contains c then 0 else 1
  | _, _ => 1

end RustLight
