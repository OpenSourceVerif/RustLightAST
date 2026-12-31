// Elements with a cell beside other fields: the cells of all elements can be written.
use std::cell::Cell;

type T = (u32, Cell<u8>);

// expect: u8 5
pub fn case_cells_stay_usable() -> u8 {
    let mut x: [T; 2] = [(1, Cell::new(1)), (2, Cell::new(2))];
    let p: *mut T = &raw mut x as *mut T;
    unsafe {
        let r: &[T] = std::slice::from_raw_parts(p, 2);
        *(&raw const (*p.add(1)).1 as *mut u8) = 5;
        r[1].1.get()
    }
}

#[repr(C)]
struct P { a: Cell<u8>, b: Cell<u32> }

pub fn case_array_of_cells() -> u32 {
    let x: [P; 2] = [P { a: Cell::new(1), b: Cell::new(2) }, P { a: Cell::new(3), b: Cell::new(4) }];
    let r: &[P] = &x;
    let s: &[P] = &r[1..];
    s[0].b.set(7);
    r[1].b.get() + x[0].b.get()
}

pub fn case_view_of_cells() -> u32 {
    let mut x: [u32; 4] = [1, 2, 3, 4];
    unsafe {
        let r: &[P] = std::slice::from_raw_parts(&raw mut x as *mut P as *const P, 2);
        let s: &P = &r[1];
        s.b.set(9);
        r[1].b.get()
    }
}
