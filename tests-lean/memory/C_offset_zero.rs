// The way to a field or an element is a move of the pointer: by 0 it is always right, wherever the pointer leads.
use std::ptr::{self, NonNull};

#[repr(C)] pub struct C { a: u16, b: (u16, u16) }

unsafe fn freed<T>(x: T) -> *mut T {
    unsafe {
        let p: *mut T = Box::into_raw(Box::new(x));
        drop(Box::from_raw(p));
        p
    }
}

pub fn case_freed_field() -> u32 {
    unsafe { let p: *mut C = freed(C { a: 1, b: (2, 3) }); let _q: *mut u16 = &raw mut (*p).a; 1 }
}

pub fn case_freed_element() -> u32 {
    unsafe { let p: *mut [u16; 2] = freed([1, 2]); let _q: *mut u16 = &raw mut (*p)[0]; 1 }
}

pub fn case_null() -> u32 {
    unsafe { let p: *mut C = ptr::null_mut::<C>(); let q: *mut u16 = &raw mut (*p).a; q.is_null() as u32 }
}

pub fn case_dangling() -> u32 {
    unsafe { let p: *mut C = NonNull::<C>::dangling().as_ptr(); let _q: *mut u16 = &raw mut (*p).a; 1 }
}

pub fn case_beyond_the_storage() -> u32 {
    let mut x: [u16; 2] = [1, 2];
    unsafe { let p: *mut [u16; 2] = (&raw mut x).wrapping_add(5); let _q: *mut u16 = &raw mut (*p)[0]; 1 }
}

pub fn case_null_slice() -> u32 {
    unsafe {
        let s: *mut [u16] = ptr::slice_from_raw_parts_mut(ptr::null_mut::<u16>(), 2);
        let _q: *mut u16 = &raw mut (*s)[0];
        1
    }
}
