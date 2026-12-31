// Behind a shared reference only the content of cells may be written; a write to the bytes between them by someone else
// takes nothing from the cells.
use std::cell::Cell;

#[repr(C)]
pub struct P { a: Cell<u8>, b: Cell<u32> }

// expect: u32 2
pub fn case_cells_stay_usable() -> u32 {
    let mut x: [u32; 2] = [1, 2];
    let p: *mut u32 = &raw mut x as *mut u32;
    unsafe { let r: &P = &*(p as *const P); *(p as *mut u8).add(1) = 5; r.a.set(3); r.b.get() }
}
