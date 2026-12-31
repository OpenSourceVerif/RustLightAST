// The same box as the argument of a function: it is protected until that has returned.
use std::ptr;

pub struct Reader { p: *const u32, out: *mut u32 }

impl Drop for Reader { fn drop(&mut self) { unsafe { *self.out = *self.p; } } }

pub struct H { x: u32, r: Reader }

fn own_drop(_b: Box<H>) {}

unsafe fn block(out: *mut u32) -> *mut H {
    unsafe {
        let b: *mut H = Box::into_raw(Box::new(H { x: 4, r: Reader { p: ptr::null(), out } }));
        (*b).r.p = &raw const (*b).x;
        b
    }
}

// expect: ub alias
pub fn case_drop() -> u32 {
    let mut o: u32 = 0;
    let po: *mut u32 = &raw mut o;
    unsafe { drop(Box::from_raw(block(po))); *po }
}

// expect: ub alias
pub fn case_own_function() -> u32 {
    let mut o: u32 = 0;
    let po: *mut u32 = &raw mut o;
    unsafe { own_drop(Box::from_raw(block(po))); *po }
}
