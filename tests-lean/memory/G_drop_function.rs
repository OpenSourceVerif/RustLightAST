// A box that ends with its scope, while the `Drop` of its content reads it.
use std::ptr;

pub struct Reader { p: *const u32, out: *mut u32 }

impl Drop for Reader { fn drop(&mut self) { unsafe { *self.out = *self.p; } } }

pub struct H { x: u32, r: Reader }

unsafe fn block(out: *mut u32) -> *mut H {
    unsafe {
        let b: *mut H = Box::into_raw(Box::new(H { x: 4, r: Reader { p: ptr::null(), out } }));
        (*b).r.p = &raw const (*b).x;
        b
    }
}

pub fn case_end_of_the_scope() -> u32 {
    let mut o: u32 = 0;
    let po: *mut u32 = &raw mut o;
    unsafe { { let _c: Box<H> = Box::from_raw(block(po)); } *po }
}
