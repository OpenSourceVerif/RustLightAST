// `mem::swap` moves values: the references in them are made anew, and have to be right where they are then.

use std::cell::{Cell, RefCell};
use std::mem;
use std::ptr;

// expect: ub alias
pub fn case_disabled() -> u64 {
    unsafe {
        let mut n = 1u32;
        let p = &raw mut n;
        let mut x = &*p;
        *p = 2;
        let k = 1u32;
        let mut y = &k;
        mem::swap(&mut x, &mut y);
        1
    }
}

// expect: ub dangling
pub fn case_dangling() -> u64 {
    unsafe {
        let b = Box::into_raw(Box::new(1u32));
        let mut x: *const u32 = b;
        drop(Box::from_raw(b));
        let k = 1u32;
        let mut y = &k;
        mem::swap(&mut *(&raw mut x as *mut &u32), &mut y);
        1
    }
}

// expect: ub alias
pub fn case_over_its_target() -> u64 {
    unsafe {
        let k = 5u32;
        let mut x: &u32 = &k;
        let p = &raw mut x;
        let mut y: &u32 = &*(p as *const u32);
        mem::swap(&mut *p, &mut y);
        1
    }
}

// expect: ub alias
pub fn case_over_its_target_second() -> u64 {
    unsafe {
        let k = 5u32;
        let mut x: &u32 = &k;
        let p = &raw mut x;
        let mut y: &u32 = &*(p as *const u32);
        mem::swap(&mut y, &mut *p);
        1
    }
}

// expect: ub alias
pub fn case_option() -> u64 {
    unsafe {
        let mut n = 1u32;
        let p = &raw mut n;
        let mut x = Some(&*p);
        *p = 2;
        let mut y = None;
        mem::swap(&mut x, &mut y);
        1
    }
}

// expect: ub alias
pub fn case_cell() -> u64 {
    unsafe {
        let mut n = 1u32;
        let p = &raw mut n;
        let x = Cell::new(&*p);
        *p = 2;
        let k = 1u32;
        let y = Cell::new(&k);
        x.swap(&y);
        1
    }
}

// expect: ub alias
pub fn case_refcell() -> u64 {
    unsafe {
        let mut n = 1u32;
        let p = &raw mut n;
        let x = RefCell::new(&*p);
        *p = 2;
        let k = 1u32;
        let y = RefCell::new(&k);
        x.swap(&y);
        1
    }
}

// expect: ub alias
pub fn case_reverse() -> u64 {
    unsafe {
        let mut n = 1u32;
        let p = &raw mut n;
        let k = 1u32;
        let mut x = [&*p, &k];
        *p = 2;
        x.reverse();
        1
    }
}

// expect: ub invalid
pub fn case_bool() -> u64 {
    unsafe {
        let mut x = 2u8;
        let mut y = true;
        mem::swap(&mut *(&raw mut x as *mut bool), &mut y);
        1
    }
}

// expect: ub alias
pub fn case_child_before() -> u32 {
    let mut n = 1u32;
    let mut k = 2u32;
    let mut a = &mut n;
    let mut b = &mut k;
    let p = &raw mut *a;
    mem::swap(&mut a, &mut b);
    unsafe {
        *p = 5;
    }
    *b
}

// expect: ub alias
pub fn case_child_before_write() -> u32 {
    let mut n = 1u32;
    let mut k = 2u32;
    let mut a = &mut n;
    let mut b = &mut k;
    let p = &raw mut *a;
    *a = 3;
    mem::swap(&mut a, &mut b);
    unsafe {
        *p = 5;
    }
    *b = 6;
    n
}

// expect: ub alias
pub fn case_cell_child() -> u32 {
    let mut n = 1u32;
    let mut k = 2u32;
    let mut a = &mut n;
    let p = &raw mut *a;
    let x = Cell::new(a);
    let y = Cell::new(&mut k);
    x.swap(&y);
    unsafe {
        *p = 5;
    }
    let r = y.into_inner();
    *r
}

// expect: ub alias
pub fn case_array() -> u32 {
    let mut n = 1u32;
    let mut k = 2u32;
    let p = &raw mut n;
    let mut x = [unsafe { &mut *p }, &mut k];
    let q = &raw mut *x[0];
    x.reverse();
    unsafe {
        *q = 5;
    }
    *x[1]
}

// expect: ub alias
pub fn case_reads() -> u32 {
    let mut n = 1u32;
    let mut k = 2u32;
    let p = &raw mut n;
    let mut a = unsafe { &mut *p };
    let mut b = &mut k;
    let s = unsafe { &mut *p };
    *s = 1;
    let c = &raw mut a;
    let d = 1;
    mem::swap(unsafe { &mut *c }, &mut b);
    1
}
