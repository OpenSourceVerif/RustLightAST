// 208. Unsafe & FFI / Unsafe Operation / Memory Operation: std::mem::transmute, MaybeUninit<T>, std::alloc::alloc

use std::alloc::{Layout, alloc, dealloc};

pub fn case_transmute() -> u32 {
    unsafe { std::mem::transmute::<[u8; 4], u32>([1, 1, 1, 1]) }
}

pub fn case_maybe_uninit() -> i32 {
    let mut m = std::mem::MaybeUninit::<i32>::uninit();
    m.write(6);
    unsafe { m.assume_init() }
}

pub fn case_alloc() -> i32 {
    let l = Layout::new::<i32>();
    unsafe {
        let p = alloc(l) as *mut i32;
        p.write(8);
        let x = p.read();
        dealloc(p as *mut u8, l);
        x
    }
}
