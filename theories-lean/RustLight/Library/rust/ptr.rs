pub fn from_ref<T: ?Sized>(r: &T) -> *const T { r }
pub fn from_mut<T: ?Sized>(r: &mut T) -> *mut T { r }
pub fn dangling<T>() -> *const T { ::std::ptr::without_provenance(::std::mem::align_of::<T>()) }
pub fn dangling_mut<T>() -> *mut T { ::std::ptr::without_provenance_mut(::std::mem::align_of::<T>()) }
pub fn with_exposed_provenance<T>(addr: usize) -> *const T { addr as *const T }
pub fn with_exposed_provenance_mut<T>(addr: usize) -> *mut T { addr as *mut T }
pub fn without_provenance_mut<T>(addr: usize) -> *mut T { ::std::ptr::without_provenance::<T>(addr) as *mut T }
pub fn slice_from_raw_parts_mut<T>(data: *mut T, len: usize) -> *mut [T] {
    ::std::ptr::slice_from_raw_parts(data as *const T, len) as *mut [T]
}
pub fn addr_eq<T: ?Sized, U: ?Sized>(p: *const T, q: *const U) -> bool { p as *const () == q as *const () }
pub fn fn_addr_eq<T, U>(f: T, g: U) -> bool {
    let (f, g): (fn(), fn()) = unsafe { (::std::mem::transmute_copy::<T, fn()>(&f), ::std::mem::transmute_copy::<U, fn()>(&g)) };
    f as *const () == g as *const ()
}

impl<T: ?Sized> NonNull<T> {
    pub fn new(ptr: *mut T) -> Option<NonNull<T>> {
        if ptr.is_null() { None } else { Some(unsafe { NonNull::new_unchecked(ptr) }) }
    }
    pub fn from_mut(r: &mut T) -> NonNull<T> { NonNull::from(r) }
    pub fn addr(self) -> ::std::num::NonZeroUsize {
        unsafe { ::std::num::NonZeroUsize::new_unchecked(self.as_ptr().addr()) }
    }
    pub fn cast<U>(self) -> NonNull<U> { unsafe { NonNull::new_unchecked(self.as_ptr() as *mut U) } }
    pub unsafe fn drop_in_place(self) { unsafe { self.as_ptr().drop_in_place() } }
}
impl<T> NonNull<T> {
    pub unsafe fn add(self, count: usize) -> NonNull<T> { unsafe { NonNull::new_unchecked(self.as_ptr().add(count)) } }
    pub unsafe fn sub(self, count: usize) -> NonNull<T> { unsafe { NonNull::new_unchecked(self.as_ptr().sub(count)) } }
    pub unsafe fn offset(self, count: isize) -> NonNull<T> {
        unsafe { NonNull::new_unchecked(self.as_ptr().offset(count)) }
    }
    pub unsafe fn offset_from(self, origin: NonNull<T>) -> isize { unsafe { self.as_ptr().offset_from(origin.as_ptr()) } }
    pub unsafe fn read(self) -> T { unsafe { self.as_ptr().read() } }
    pub unsafe fn read_unaligned(self) -> T { unsafe { self.as_ptr().read_unaligned() } }
    pub unsafe fn write(self, val: T) { unsafe { self.as_ptr().write(val) } }
    pub unsafe fn write_unaligned(self, val: T) { unsafe { self.as_ptr().write_unaligned(val) } }
    pub unsafe fn write_bytes(self, val: u8, count: usize) { unsafe { self.as_ptr().write_bytes(val, count) } }
    pub unsafe fn replace(self, src: T) -> T { unsafe { self.as_ptr().replace(src) } }
    pub unsafe fn swap(self, with: NonNull<T>) { unsafe { self.as_ptr().swap(with.as_ptr()) } }
    pub unsafe fn copy_to(self, dest: NonNull<T>, count: usize) { unsafe { self.as_ptr().copy_to(dest.as_ptr(), count) } }
    pub unsafe fn copy_from(self, src: NonNull<T>, count: usize) { unsafe { self.as_ptr().copy_from(src.as_ptr(), count) } }
    pub unsafe fn copy_to_nonoverlapping(self, dest: NonNull<T>, count: usize) {
        unsafe { self.as_ptr().copy_to_nonoverlapping(dest.as_ptr(), count) }
    }
    pub unsafe fn copy_from_nonoverlapping(self, src: NonNull<T>, count: usize) {
        unsafe { self.as_ptr().copy_from_nonoverlapping(src.as_ptr(), count) }
    }
    pub fn is_aligned(self) -> bool { self.as_ptr().is_aligned() }
    pub fn align_offset(self, align: usize) -> usize { self.as_ptr().align_offset(align) }
    pub unsafe fn offset_from_unsigned(self, origin: NonNull<T>) -> usize {
        unsafe { self.as_ptr().offset_from_unsigned(origin.as_ptr() as *const T) }
    }
    pub unsafe fn byte_offset(self, count: isize) -> NonNull<T> { unsafe { NonNull::new_unchecked(self.as_ptr().byte_offset(count)) } }
    pub unsafe fn byte_offset_from<U>(self, origin: NonNull<U>) -> isize {
        unsafe { self.as_ptr().byte_offset_from(origin.as_ptr() as *const U) }
    }
    pub unsafe fn byte_add(self, count: usize) -> NonNull<T> { unsafe { NonNull::new_unchecked(self.as_ptr().byte_add(count)) } }
    pub unsafe fn byte_sub(self, count: usize) -> NonNull<T> { unsafe { NonNull::new_unchecked(self.as_ptr().byte_sub(count)) } }
    pub unsafe fn read_volatile(self) -> T { unsafe { self.as_ptr().read_volatile() } }
    pub unsafe fn write_volatile(self, val: T) { unsafe { self.as_ptr().write_volatile(val) } }
}
impl<T> NonNull<[T]> {
    pub fn slice_from_raw_parts(data: NonNull<T>, len: usize) -> NonNull<[T]> {
        unsafe { NonNull::new_unchecked(::std::ptr::slice_from_raw_parts_mut(data.as_ptr(), len)) }
    }
    pub fn len(self) -> usize { self.as_ptr().len() }
    pub fn is_empty(self) -> bool { self.len() == 0 }
}
