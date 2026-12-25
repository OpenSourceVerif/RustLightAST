// E. wrong uses of alloc and dealloc

use std::alloc::{Layout, alloc, dealloc};

// expect: ub dangling
pub fn case_read_after_dealloc() -> i32 {
    unsafe {
        let l: Layout = Layout::new::<i32>();
        let p: *mut i32 = alloc(l) as *mut i32;
        *p = 5;
        dealloc(p as *mut u8, l);
        *p
    }
}

// expect: ub free
pub fn case_dealloc_twice() {
    unsafe {
        let l: Layout = Layout::new::<i32>();
        let p: *mut u8 = alloc(l);
        dealloc(p, l);
        dealloc(p, l);
    }
}

// expect: ub free
pub fn case_other_layout() {
    unsafe {
        let p: *mut u8 = alloc(Layout::array::<i32>(3).unwrap());
        dealloc(p, Layout::array::<i32>(2).unwrap());
    }
}

// expect: ub free
pub fn case_not_the_start() {
    unsafe {
        let l: Layout = Layout::array::<i32>(3).unwrap();
        let p: *mut i32 = alloc(l) as *mut i32;
        dealloc(p.add(1) as *mut u8, l);
    }
}
