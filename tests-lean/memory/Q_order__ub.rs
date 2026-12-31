// Two rules are broken; which one is reported.
use std::mem::MaybeUninit;
use std::alloc::{Layout, alloc, dealloc};

// expect: ub null
pub fn case_number_of_the_end() -> i32 {
    let x: i32 = 1;
    unsafe { *((&raw const x as usize + 4) as *const i32) }
}

// expect: ub null
pub fn case_number_of_a_freed_block() -> u8 {
    let l: Layout = Layout::new::<u32>();
    unsafe {
        let p: *mut u8 = alloc(l);
        let n: usize = p as usize;
        dealloc(p, l);
        *(n as *mut u8)
    }
}

// expect: ub alias
pub fn case_borrow_before_value() -> u32 {
    let mut x: MaybeUninit<u32> = MaybeUninit::uninit();
    let q: *mut MaybeUninit<u32> = &raw mut x;
    unsafe {
        let p: *mut u32 = &raw mut *(&mut *(q as *mut u32));
        *q = MaybeUninit::uninit();
        *p
    }
}

// expect: ub align
pub fn case_alignment_before_bounds() -> u32 {
    let x: [u32; 2] = [1, 2];
    let mut y: u32 = 0;
    let p: *const u8 = &raw const x as *const u8;
    unsafe { std::ptr::copy_nonoverlapping(p.wrapping_add(6) as *const u32, &raw mut y, 1); }
    y
}

// expect: ub align
pub fn case_alignment_before_value() -> u32 {
    let x: [MaybeUninit<u32>; 2] = [MaybeUninit::uninit(); 2];
    let p: *const u8 = &raw const x as *const u8;
    unsafe { *(p.add(2) as *const u32) }
}
