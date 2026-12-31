// Places behind overloaded operators: the operator reads the whole target
use std::cell::{Cell, RefCell};

use std::mem::ManuallyDrop;

use std::rc::Rc;

// expect: ub alias
pub fn case_read_between_writes() -> u32 {
    let mut v: Vec<u32> = vec![1, 2];
    let q: *mut u32 = &raw mut v[0];
    unsafe { *q = 5; }
    let x: u32 = v[1];
    unsafe { *q = 6; }
    x + v[0]
}

// expect: ub alias
pub fn case_cells_in_vec_mut() -> u32 {
    let mut v: Vec<Cell<u32>> = vec![Cell::new(1), Cell::new(2)];
    let q: *mut Cell<u32> = &raw mut v[0];
    v[0].set(3);
    unsafe { (*q).get() }
}

// expect: ub alias
pub fn case_guard_field() -> u32 {
    let c: RefCell<(u32, u32)> = RefCell::new((3, 4));
    let mut g: std::cell::RefMut<'_, (u32, u32)> = c.borrow_mut();
    let q: *mut u32 = &raw mut g.0;
    unsafe { *q = 5; }
    g.1 = 3;
    unsafe { *q = 6; }
    g.0 + g.1
}

// expect: ub alias
pub fn case_manual_field_again() -> u32 {
    let mut m: ManuallyDrop<(u32, u32)> = ManuallyDrop::new((1, 2));
    let q: *mut u32 = &raw mut m.0;
    unsafe { *q = 3; }
    let s: u32 = m.0 + m.1;
    unsafe { *q = 3; }
    s
}

// expect: ub alias
pub fn case_method_on_vec() -> u32 {
    let mut v: Vec<u32> = vec![2, 1];
    let q: *mut u32 = &raw mut v[0];
    unsafe { *q = 5; }
    v.reverse();
    unsafe { *q = 6; }
    v[0]
}

// expect: ub alias
pub fn case_swap_elements() -> u32 {
    let mut v: Vec<u32> = vec![1, 2];
    let a: *mut u32 = &raw mut v[0];
    let b: *mut u32 = &raw mut v[1];
    unsafe {
        let x: u32 = *a;
        *a = *b;
        *b = x;
        let c: *mut u32 = &raw mut v[1];
        *c = 9;
        *a = 7;
    }
    v[0]
}
