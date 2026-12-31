// A `NonNull` that is null is no value
use std::ptr::{self, NonNull};

// expect: ub invalid
pub fn case_not_used() -> u32 {
    unsafe {
        let _n: NonNull<u8> = NonNull::new_unchecked(ptr::null_mut::<u8>());
        1
    }
}

// expect: ub invalid
pub fn case_from_a_number() -> u32 {
    let z: usize = 0;
    unsafe {
        let p: *mut u8 = NonNull::new_unchecked(z as *mut u8).as_ptr();
        p.is_null() as u32
    }
}

// expect: ub invalid
pub fn case_in_an_option() -> u32 {
    let z: usize = 0;
    unsafe {
        let n: Option<NonNull<u8>> = Some(NonNull::new_unchecked(z as *mut u8));
        n.is_some() as u32
    }
}

// expect: ub invalid
pub fn case_slice() -> u32 {
    unsafe {
        let n: NonNull<[u8]> = NonNull::new_unchecked(ptr::slice_from_raw_parts_mut(ptr::null_mut::<u8>(), 0));
        n.len() as u32
    }
}

// expect: ub invalid
pub fn case_access() -> u32 {
    let z: usize = 0;
    unsafe {
        NonNull::new_unchecked(z as *mut u8).write(1);
        1
    }
}

// expect: ub invalid
pub fn case_transmute_is_right() -> u32 {
    let z: usize = 0;
    unsafe {
        let _n: NonNull<u8> = std::mem::transmute::<usize, NonNull<u8>>(z);
        1
    }
}
