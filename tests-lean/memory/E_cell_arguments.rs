// An argument with a cell in it is protected during a call of the library, and so ends by a write of others
use std::cell::Cell;

use std::mem::{ManuallyDrop, MaybeUninit};

use std::ptr::NonNull;

// expect: u32 5
pub fn case_no_function() -> u32 {
    let mut x: [u32; 2] = [1, 2];
    let p: *mut u32 = &raw mut x as *mut u32;
    unsafe {
        let r: &mut [Cell<u32>] = std::slice::from_raw_parts_mut(p as *mut Cell<u32>, 2);
        let q: *mut u32 = &raw mut *r as *mut u32;
        *p = 5;
        *q
    }
}

// expect: u32 5
pub fn case_index() -> u32 {
    let mut x: [u32; 2] = [1, 2];
    let p: *mut u32 = &raw mut x as *mut u32;
    unsafe {
        let r: &mut [Cell<u32>] = std::slice::from_raw_parts_mut(p as *mut Cell<u32>, 2);
        let q: *mut u32 = &raw mut r[1] as *mut u32;
        *p.add(1) = 5;
        *q
    }
}

// expect: u32 5
pub fn case_non_null_as_mut() -> u32 {
    let mut x: u32 = 1;
    let p: *mut u32 = &raw mut x;
    unsafe {
        let mut n: NonNull<Cell<u32>> = NonNull::new_unchecked(p as *mut Cell<u32>);
        let r: &mut Cell<u32> = n.as_mut();
        let q: *mut u32 = &raw mut *r as *mut u32;
        *p = 5;
        *q
    }
}
