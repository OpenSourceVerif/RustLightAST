// A reference to an empty slice of numbers: around it everything is frozen.
use std::cell::Cell;

// expect: ub alias
pub fn case_no_cells() -> u32 {
    let mut x: u32 = 1;
    let p: *mut u32 = &raw mut x;
    unsafe {
        let r: &[u32] = std::slice::from_raw_parts(p, 0);
        *(&raw const *r as *mut u32) = 5;
        *p
    }
}
