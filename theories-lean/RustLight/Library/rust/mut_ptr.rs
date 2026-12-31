impl<T> *mut T {
    pub fn is_aligned(self) -> bool { self.addr() % ::std::mem::align_of::<T>() == 0 }
    pub fn align_offset(self, align: usize) -> usize {
        if !align.is_power_of_two() { panic!("align_offset: align is not a power-of-two"); }
        let mut n: usize = 0;
        while n < align {
            if self.wrapping_add(n).addr() % align == 0 { return n; }
            n += 1;
        }
        usize::MAX
    }
    pub fn map_addr<F: FnOnce(usize) -> usize>(self, f: F) -> *mut T { self.with_addr(f(self.addr())) }
    pub unsafe fn byte_add(self, count: usize) -> *mut T { unsafe { (self as *mut u8).add(count) as *mut T } }
    pub unsafe fn byte_sub(self, count: usize) -> *mut T { unsafe { (self as *mut u8).sub(count) as *mut T } }
    pub unsafe fn byte_offset(self, count: isize) -> *mut T { unsafe { (self as *mut u8).offset(count) as *mut T } }
    pub fn wrapping_byte_add(self, count: usize) -> *mut T { (self as *mut u8).wrapping_add(count) as *mut T }
    pub fn wrapping_byte_sub(self, count: usize) -> *mut T { (self as *mut u8).wrapping_sub(count) as *mut T }
    pub fn wrapping_byte_offset(self, count: isize) -> *mut T { (self as *mut u8).wrapping_offset(count) as *mut T }
    pub unsafe fn byte_offset_from<U>(self, origin: *const U) -> isize {
        unsafe { (self as *mut u8).offset_from(origin as *const u8) }
    }
    pub unsafe fn offset_from_unsigned(self, origin: *const T) -> usize {
        let d = unsafe { self.offset_from(origin) };
        if d < 0 { unsafe { ::std::hint::unreachable_unchecked() } }
        d as usize
    }
    pub unsafe fn byte_offset_from_unsigned<U>(self, origin: *mut U) -> usize {
        unsafe { (self as *const u8).offset_from_unsigned(origin as *const u8) }
    }
    pub unsafe fn copy_from(self, src: *const T, count: usize) { unsafe { ::std::ptr::copy(src, self, count) } }
    pub unsafe fn copy_from_nonoverlapping(self, src: *const T, count: usize) {
        unsafe { ::std::ptr::copy_nonoverlapping(src, self, count) }
    }
}
impl<T> *mut [T] {
    pub fn is_empty(self) -> bool { self.len() == 0 }
}
impl<T: ?Sized> *mut T {
    pub unsafe fn as_ref<'a>(self) -> Option<&'a T> {
        if self.is_null() { None } else { Some(unsafe { &*self }) }
    }
    pub unsafe fn as_mut<'a>(self) -> Option<&'a mut T> {
        if self.is_null() { None } else { Some(unsafe { &mut *self }) }
    }
}
