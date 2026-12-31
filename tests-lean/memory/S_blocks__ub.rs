// Two mutable references into one cell, and a block that is freed with another alignment.
use std::alloc::{alloc, dealloc, handle_alloc_error, realloc, Layout};

use std::cell::{Cell, UnsafeCell};

pub struct Bad { v: UnsafeCell<u32> }

// expect: ub alias
pub fn case_two_borrows() -> u32 {
    let b: Bad = Bad { v: UnsafeCell::new(1) };
    unsafe {
        let x: &mut u32 = &mut *b.v.get();
        let y: &mut u32 = &mut *b.v.get();
        *x += 1;
        *y += 1;
        *x
    }
}

// expect: ub free
pub fn case_wrong_layout() -> u8 {
    unsafe {
        let p: *mut u8 = alloc(Layout::from_size_align(16, 8).unwrap());
        p.write(3);
        let x: u8 = *p;
        dealloc(p, Layout::from_size_align(16, 4).unwrap());
        x
    }
}
