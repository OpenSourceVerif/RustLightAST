// E. reads of uninitialised memory

use std::alloc::{Layout, alloc, dealloc};
use std::mem::MaybeUninit;

struct P {
    x: i32,
    y: i32,
}

// expect: ub uninit
pub fn case_never_written() -> i32 {
    let m: MaybeUninit<i32> = MaybeUninit::uninit();
    unsafe { m.assume_init() }
}

// expect: ub uninit
pub fn case_field_not_written() -> i32 {
    let mut m: MaybeUninit<P> = MaybeUninit::uninit();
    let p: *mut P = m.as_mut_ptr();
    unsafe {
        (*p).x = 1;
        (*p).y
    }
}

// expect: ub uninit
pub fn case_array_not_complete() -> i32 {
    let mut m: MaybeUninit<[i32; 3]> = MaybeUninit::uninit();
    let p: *mut i32 = m.as_mut_ptr() as *mut i32;
    unsafe {
        *p = 1;
        *p.add(1) = 2;
        let a: [i32; 3] = m.assume_init();
        a[0]
    }
}

// expect: ub uninit
pub fn case_new_block() -> i32 {
    unsafe {
        let l: Layout = Layout::new::<i32>();
        let p: *mut i32 = alloc(l) as *mut i32;
        let x: i32 = *p;
        dealloc(p as *mut u8, l);
        x
    }
}
