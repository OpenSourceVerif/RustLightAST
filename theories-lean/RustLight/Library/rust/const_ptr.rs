impl<T> *const T {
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
    pub fn map_addr<F: FnOnce(usize) -> usize>(self, f: F) -> *const T { self.with_addr(f(self.addr())) }
    pub unsafe fn byte_add(self, count: usize) -> *const T { unsafe { (self as *const u8).add(count) as *const T } }
    pub unsafe fn byte_sub(self, count: usize) -> *const T { unsafe { (self as *const u8).sub(count) as *const T } }
    pub unsafe fn byte_offset(self, count: isize) -> *const T { unsafe { (self as *const u8).offset(count) as *const T } }
    pub fn wrapping_byte_add(self, count: usize) -> *const T { (self as *const u8).wrapping_add(count) as *const T }
    pub fn wrapping_byte_sub(self, count: usize) -> *const T { (self as *const u8).wrapping_sub(count) as *const T }
    pub fn wrapping_byte_offset(self, count: isize) -> *const T { (self as *const u8).wrapping_offset(count) as *const T }
    pub unsafe fn byte_offset_from<U>(self, origin: *const U) -> isize {
        unsafe { (self as *const u8).offset_from(origin as *const u8) }
    }
    pub unsafe fn offset_from_unsigned(self, origin: *const T) -> usize {
        let d = unsafe { self.offset_from(origin) };
        if d < 0 { unsafe { ::std::hint::unreachable_unchecked() } }
        d as usize
    }
    pub unsafe fn byte_offset_from_unsigned<U>(self, origin: *const U) -> usize {
        unsafe { (self as *const u8).offset_from_unsigned(origin as *const u8) }
    }
}
impl<T> *const [T] {
    pub fn is_empty(self) -> bool { self.len() == 0 }
}
impl<T: ?Sized> *const T {
    pub unsafe fn as_ref<'a>(self) -> Option<&'a T> {
        if self.is_null() { None } else { Some(unsafe { &*self }) }
    }
}
