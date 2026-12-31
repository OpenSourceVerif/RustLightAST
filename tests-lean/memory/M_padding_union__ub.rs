// A copy of a union, or of a MaybeUninit, as a value loses the bytes that are padding in all fields.
use std::mem::MaybeUninit;
#[derive(Clone, Copy)]
#[repr(C)]
pub struct S { a: u8, b: u32 }

#[derive(Clone, Copy)]
#[repr(C)]
pub union U { a: u16, s: S }

// expect: ub uninit
pub fn case_union() -> u8 {
    let mut x: MaybeUninit<U> = MaybeUninit::uninit();
    let p: *mut U = &raw mut x as *mut U;
    unsafe {
        p.write_bytes(1, 1);
        let y: U = *p;
        *(&raw const y as *const u8).add(3)
    }
}

// expect: ub uninit
pub fn case_zeroed() -> u8 {
    let x: MaybeUninit<U> = MaybeUninit::zeroed();
    unsafe { *(&raw const x as *const u8).add(3) }
}
