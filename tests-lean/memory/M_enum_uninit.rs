// References into an enum whose bytes have become uninitialised
use std::mem::MaybeUninit;

use std::ptr::{self, NonNull};

// expect: u32 1
pub fn case_raw_of_the_reference() -> u32 {
    let mut x: MaybeUninit<Option<bool>> = MaybeUninit::new(Some(true));
    let mut y: MaybeUninit<Option<bool>> = MaybeUninit::uninit();
    let p: *mut Option<bool> = x.as_mut_ptr();
    unsafe {
        let r: &mut bool = match &mut *p { Some(a) => a, _ => panic!() };
        ptr::copy(y.as_mut_ptr(), p, 1);
        let _q: *mut bool = &raw mut *r;
        1
    }
}

// expect: u32 1
pub fn case_shared_reference() -> u32 {
    let mut x: MaybeUninit<Option<u32>> = MaybeUninit::new(Some(1));
    let mut y: MaybeUninit<Option<u32>> = MaybeUninit::uninit();
    let p: *mut Option<u32> = x.as_mut_ptr();
    unsafe {
        let r: &u32 = match &*p { Some(a) => a, _ => panic!() };
        ptr::copy(y.as_mut_ptr(), p, 1);
        let _q: *const u32 = &raw const *r;
        1
    }
}

// expect: u32 0
pub fn case_write_after_uninit() -> u32 {
    let mut x: Option<bool> = Some(true);
    let p: *mut Option<bool> = &raw mut x;
    unsafe {
        let r: &mut bool = match &mut *p { Some(a) => a, _ => panic!() };
        *(&raw mut *r as *mut MaybeUninit<bool>) = MaybeUninit::uninit();
        *r = false;
        *r as u32
    }
}

// expect: u32 1
pub fn case_vec() -> u32 {
    let mut v: Vec<Option<NonNull<u8>>> = Vec::with_capacity(3);
    v.push(Some(NonNull::dangling()));
    let p: *mut Option<NonNull<u8>> = v.as_mut_ptr();
    unsafe {
        let r: &mut NonNull<u8> = match &mut *p { Some(a) => a, _ => panic!() };
        ptr::copy(p.add(1), p, 1);
        let _q: *mut NonNull<u8> = &raw mut *r;
        1
    }
}

// expect: u32 0
pub fn case_raw_pointer_is_right() -> u32 {
    let mut x: Option<bool> = Some(true);
    let p: *mut Option<bool> = &raw mut x;
    unsafe {
        let r: &mut bool = match &mut *p { Some(a) => a, _ => panic!() };
        let q: *mut bool = &raw mut *r;
        *(q as *mut MaybeUninit<bool>) = MaybeUninit::uninit();
        *q = false;
        *q as u32
    }
}

// expect: u32 1
pub fn case_tuple_is_right() -> u32 {
    let mut x: MaybeUninit<(bool, u8)> = MaybeUninit::new((true, 1));
    let mut y: MaybeUninit<(bool, u8)> = MaybeUninit::uninit();
    let p: *mut (bool, u8) = x.as_mut_ptr();
    unsafe {
        let r: &mut bool = match &mut *p { (a, _) => a };
        ptr::copy(y.as_mut_ptr(), p, 1);
        let _q: *mut bool = &raw mut *r;
        1
    }
}
