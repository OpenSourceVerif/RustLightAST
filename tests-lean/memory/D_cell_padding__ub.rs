// Behind a shared reference only the content of cells may be written, not the bytes between them.
use std::cell::{Cell, RefCell};

#[repr(C)]
pub struct P { a: Cell<u8>, b: Cell<u32> }

#[repr(C)]
pub struct Q { a: Cell<u8>, n: u8, b: Cell<u32> }

// expect: ub alias
pub fn case_only_cells() -> u32 {
    let mut x: [u32; 2] = [1, 2];
    let p: *mut u32 = &raw mut x as *mut u32;
    unsafe { let r: &P = &*(p as *const P); *(&raw const *r as *mut u8).add(1) = 5; }
    1
}

// expect: ub alias
pub fn case_other_field() -> u32 {
    let mut x: [u32; 2] = [1, 2];
    let p: *mut u32 = &raw mut x as *mut u32;
    unsafe { let r: &Q = &*(p as *const Q); *(&raw const *r as *mut u8).add(2) = 5; }
    1
}

// expect: ub alias
pub fn case_read_after_a_write() -> u8 {
    let mut x: [u32; 2] = [1, 2];
    let p: *mut u32 = &raw mut x as *mut u32;
    unsafe { let r: &P = &*(p as *const P); *(p as *mut u8).add(1) = 5; *(&raw const *r as *const u8).add(1) }
}

#[repr(C)]
struct M { n: u32, c: Cell<u32> }

// expect: ub alias
pub fn case_padding_in_array() -> u32 {
    let mut x: [u32; 4] = [1, 2, 3, 4];
    let p: *mut u32 = &raw mut x as *mut u32;
    unsafe {
        let r: &[P; 2] = &*(p as *const [P; 2]);
        *(&raw const *r as *mut u8).add(9) = 5;
    }
    1
}

// expect: ub alias
pub fn case_padding_in_slice() -> u32 {
    let x: [P; 2] = [P { a: Cell::new(1), b: Cell::new(2) }, P { a: Cell::new(3), b: Cell::new(4) }];
    let r: &[P] = &x[1..];
    unsafe { *(&raw const *r as *mut u8).add(1) = 5; }
    1
}

// expect: ub alias
pub fn case_number_in_array() -> u32 {
    let x: [M; 2] = [M { n: 1, c: Cell::new(2) }, M { n: 3, c: Cell::new(4) }];
    let r: &[M; 2] = &x;
    unsafe { *(&raw const *r as *mut u32).add(2) = 5; }
    x[1].n
}

// expect: ub alias
pub fn case_padding_of_ref_cell() -> u32 {
    let x: RefCell<u32> = RefCell::new(1);
    let r: &RefCell<u32> = &x;
    let base: *mut u8 = &raw const *r as *mut u8;
    let value: usize = r.as_ptr() as usize - base as usize;
    unsafe { *(base.add(if value == 8 { 12 } else { 4 })) = 5; }
    1
}

// expect: ub alias
pub fn case_padding_in_tuple() -> u32 {
    let x: (P, u8) = (P { a: Cell::new(1), b: Cell::new(2) }, 1);
    let r: &(P, u8) = &x;
    unsafe { *(&raw const r.0 as *mut u8).add(2) = 5; }
    1
}
