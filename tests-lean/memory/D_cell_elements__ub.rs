// Elements with a cell beside other fields: only the cells can be written.
use std::cell::Cell;

type T = (u32, Cell<u8>);

// expect: ub alias
pub fn case_shared_slice() -> u32 {
    let mut x: [T; 1] = [(1, Cell::new(1))];
    let p: *mut T = &raw mut x as *mut T;
    unsafe {
        let r: &[T] = std::slice::from_raw_parts(p, 1);
        *(&raw const *r as *mut u32) = 2;
    }
    1
}

// expect: ub alias
pub fn case_shared_array() -> u32 {
    let mut x: [T; 1] = [(1, Cell::new(1))];
    let p: *mut [T; 1] = &raw mut x;
    unsafe {
        let r: &[T; 1] = &*p;
        *(&raw const *r as *mut u32) = 2;
    }
    1
}

// expect: ub alias
pub fn case_field_changed() -> u32 {
    let mut x: [T; 2] = [(1, Cell::new(1)), (2, Cell::new(2))];
    let p: *mut T = &raw mut x as *mut T;
    unsafe {
        let r: &[T] = std::slice::from_raw_parts(p, 2);
        (*p.add(1)).0 = 5;
        r[1].0
    }
}

// expect: ub alias
pub fn case_mutable_slice() -> u32 {
    let mut x: [T; 1] = [(1, Cell::new(1))];
    let p: *mut T = &raw mut x as *mut T;
    unsafe {
        let r: &mut [T] = std::slice::from_raw_parts_mut(p, 1);
        let q: *mut T = &raw mut *r as *mut T;
        (*p).0 = 5;
        (*q).0
    }
}

// expect: ub alias
pub fn case_one_element() -> u32 {
    let mut x: T = (1, Cell::new(1));
    let p: *mut T = &raw mut x;
    unsafe {
        let r: &T = &*p;
        *(&raw const *r as *mut u32) = 2;
    }
    1
}
