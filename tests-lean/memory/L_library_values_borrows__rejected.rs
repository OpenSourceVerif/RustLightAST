// L. `OnceCell` and arrays of cells: borrows

use std::cell::{Cell, OnceCell};

// expect: rejected E0502
pub fn case_taken() -> i32 {
    let mut o: OnceCell<i32> = OnceCell::new();
    let r = o.get_or_init(|| 5);
    o.take();
    *r
}

// expect: rejected E0506
pub fn case_array_of_cells() -> i32 {
    let mut a = [1, 2];
    let cells = Cell::from_mut(&mut a).as_array_of_cells();
    a[0] = 3;
    cells[0].get()
}

// expect: rejected E0597
pub fn case_slice_of_cells() -> i32 {
    let s: &[Cell<i32>];
    {
        let a = Cell::new([1, 2]);
        let t: &Cell<[i32]> = &a;
        s = t.as_slice_of_cells();
    }
    s[0].get()
}
