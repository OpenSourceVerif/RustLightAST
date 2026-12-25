// D. UnsafeCell

use std::cell::UnsafeCell;

struct Half {
    v: UnsafeCell<i32>,
    n: i32,
}

// A reference to what is inside the cell is an ordinary reference.
// expect: ub alias
pub fn case_written_while_borrowed() -> i32 {
    let c: UnsafeCell<i32> = UnsafeCell::new(5);
    unsafe {
        let r: &i32 = &*c.get();
        *c.get() = 6;
        *r
    }
}

// expect: ub alias
pub fn case_two_mutable_references() -> i32 {
    let c: UnsafeCell<i32> = UnsafeCell::new(5);
    unsafe {
        let a: &mut i32 = &mut *c.get();
        let b: &mut i32 = &mut *c.get();
        *a = 6;
        *b = 7;
    }
    c.into_inner()
}

// Only the field v may be written through a shared reference.
// expect: ub alias
pub fn case_field_next_to_the_cell() -> i32 {
    let h: Half = Half {
        v: UnsafeCell::new(5),
        n: 1,
    };
    let r: &Half = &h;
    let p: *mut i32 = &raw const r.n as *mut i32;
    unsafe {
        *r.v.get() = 6;
        *p = 7;
    }
    h.n
}
