// An argument of `Cell::set` and the like has a reference to the place that is written.
use std::cell::Cell;

use std::mem::MaybeUninit;

fn own_set(c: &Cell<Option<&'static u64>>, v: Option<&'static u64>) { unsafe { *c.as_ptr() = v; } }

// expect: ub alias
pub fn case_set() -> u32 {
    let mut x: u64 = 0;
    let p: *mut u64 = &raw mut x;
    unsafe {
        let c: &Cell<Option<&'static u64>> = &*(p as *const Cell<Option<&'static u64>>);
        c.set(Some(&*p));
        1
    }
}

// expect: ub alias
pub fn case_replace() -> u32 {
    let mut x: u64 = 0;
    let p: *mut u64 = &raw mut x;
    unsafe {
        let c: &Cell<Option<&'static u64>> = &*(p as *const Cell<Option<&'static u64>>);
        let _y: Option<&'static u64> = c.replace(Some(&*p));
        1
    }
}

// expect: ub alias
pub fn case_maybe_uninit_write() -> u32 {
    let mut x: MaybeUninit<Option<&'static u64>> = MaybeUninit::new(None);
    let p: *mut u64 = x.as_mut_ptr() as *mut u64;
    unsafe {
        let r: &'static u64 = &*p;
        let m: &mut MaybeUninit<Option<&'static u64>> = &mut *(p as *mut MaybeUninit<Option<&'static u64>>);
        m.write(Some(r));
        1
    }
}

// expect: ub alias
pub fn case_own_function_is_right() -> u32 {
    let mut x: u64 = 0;
    let p: *mut u64 = &raw mut x;
    unsafe {
        let c: &Cell<Option<&'static u64>> = &*(p as *const Cell<Option<&'static u64>>);
        own_set(c, Some(&*p));
        1
    }
}
