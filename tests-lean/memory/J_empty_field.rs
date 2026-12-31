// An assignment to a field without bytes writes nothing.
use std::mem::MaybeUninit;

#[derive(Clone, Copy)]
pub struct Z { a: u32, b: [i16; 0] }

// expect: u32 2
pub fn case_empty_array() -> u32 {
    let mut x: Z = Z { a: 1, b: [] };
    let p: *mut Z = &raw mut x;
    unsafe {
        let r: &mut Z = &mut *p;
        let q: *mut Z = &raw mut *r;
        *p = Z { a: 2, b: [] };
        (*q).b = [];
    }
    x.a
}

// expect: u32 2
pub fn case_unit() -> u32 {
    let mut x: (u32, ()) = (1, ());
    let p: *mut (u32, ()) = &raw mut x;
    unsafe {
        let r: &mut (u32, ()) = &mut *p;
        let q: *mut (u32, ()) = &raw mut *r;
        *p = (2, ());
        (*q).1 = ();
    }
    x.0
}

// expect: u32 2
pub fn case_maybe_uninit() -> u32 {
    let mut x: MaybeUninit<Z> = MaybeUninit::new(Z { a: 1, b: [] });
    let p: *mut Z = x.as_mut_ptr();
    x = MaybeUninit::new(Z { a: 2, b: [] });
    unsafe { (*p).b = []; x.assume_init().a }
}
