// `Cell::swap` with itself does nothing, and with a cell that overlaps it panics.
use std::cell::Cell;

pub fn case_padding() -> u32 {
    let mut x: (u8, u32) = (1, 2);
    let p: *mut u8 = &raw mut x as *mut u8;
    let gap: usize = if (&raw const x.0 as usize) == (p as usize) { 1 } else { 5 };
    unsafe {
        *p.add(gap) = 7;
        let c: &Cell<(u8, u32)> = &*(p as *const Cell<(u8, u32)>);
        c.swap(c);
        *p.add(gap) as u32
    }
}

pub fn case_other_borrow() -> u32 {
    let mut x: u32 = 1;
    let p: *mut u32 = &raw mut x;
    unsafe {
        let r: &u32 = &*p;
        let c: &Cell<u32> = &*(p as *const Cell<u32>);
        Cell::swap(c, c);
        *r
    }
}

pub fn case_overlap_panics() -> u32 {
    let mut x: [u8; 6] = [1, 2, 3, 4, 5, 6];
    let p: *mut u8 = &raw mut x as *mut u8;
    unsafe {
        let a: &Cell<[u8; 4]> = &*(p as *const Cell<[u8; 4]>);
        let b: &Cell<[u8; 4]> = &*(p.add(2) as *const Cell<[u8; 4]>);
        a.swap(b);
        1
    }
}
