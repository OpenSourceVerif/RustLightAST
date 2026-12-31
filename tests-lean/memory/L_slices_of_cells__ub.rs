// L. `Cell<[T]>`: a pointer that the cells have ended

use std::cell::Cell;

// expect: ub alias
pub fn case_older_pointer() -> i32 {
    let mut a = [1, 2, 3, 4];
    let r = &a[1] as *const i32;
    let s = Cell::from_mut(&mut a[1..]).as_slice_of_cells();
    s[0].set(4);
    let x = unsafe { *r };
    s[0].set(x);
    a[1]
}
