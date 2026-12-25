// C. functions of std::ptr

use std::ptr;

pub fn case_read_and_write() -> i32 {
    let mut x: i32 = 1;
    let p: *mut i32 = &raw mut x;
    unsafe {
        ptr::write(p, 5);
        let a: i32 = ptr::read(p);
        p.write(6);
        a * 10 + p.read()
    }
}

pub fn case_replace() -> i32 {
    let mut x: i32 = 1;
    let old: i32 = unsafe { ptr::replace(&raw mut x, 4) };
    old * 10 + x
}

pub fn case_swap() -> i32 {
    let mut x: i32 = 1;
    let mut y: i32 = 2;
    unsafe {
        ptr::swap(&raw mut x, &raw mut y);
    }
    x * 10 + y
}

// The value has two owners after the read, and one of them must not drop it.
pub fn case_read_an_owner() -> i32 {
    let a: Box<i32> = Box::new(3);
    let b: Box<i32> = unsafe { ptr::read(&a) };
    std::mem::forget(a);
    *b
}

pub fn case_copy() -> i32 {
    let mut a: [i32; 4] = [1, 2, 3, 4];
    let b: [i32; 2] = [8, 9];
    let p: *mut i32 = &raw mut a as *mut i32;
    unsafe {
        ptr::copy(p, p.add(1), 3);
        ptr::copy_nonoverlapping(&raw const b as *const i32, p.add(2), 2);
    }
    a[0] * 1000 + a[1] * 100 + a[2] * 10 + a[3]
}
