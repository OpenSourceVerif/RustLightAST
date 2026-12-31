// The way to a field or an element has to be in the storage, also if nothing is read.
#[repr(C)] pub struct C { a: u16, b: (u16, u16) }

unsafe fn freed<T>(x: T) -> *mut T {
    unsafe {
        let p: *mut T = Box::into_raw(Box::new(x));
        drop(Box::from_raw(p));
        p
    }
}

// expect: ub dangling
pub fn case_second_element_of_a_freed_slice() -> u32 {
    unsafe {
        let p: *mut [u16; 2] = freed([1, 2]);
        let s: *mut [u16] = p as *mut [u16];
        let _q: *mut u16 = &raw mut (*s)[1];
        1
    }
}

// expect: ub dangling
pub fn case_second_field_is_right() -> u32 {
    unsafe { let p: *mut C = freed(C { a: 1, b: (2, 3) }); let _q: *mut u16 = &raw mut (*p).b.0; 1 }
}
