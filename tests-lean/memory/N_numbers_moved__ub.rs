// Pointers made from numbers that lead nowhere.
use std::ptr;

// expect: ub null
pub fn case_not_exposed() -> i32 {
    let x = 5i32;
    let n = (&raw const x).addr();
    let q = ptr::with_exposed_provenance::<i32>(n);
    unsafe { *q }
}

// expect: ub null
pub fn case_without_provenance() -> i32 {
    let x = 5i32;
    let n = (&raw const x).expose_provenance();
    let q = ptr::without_provenance::<i32>(n);
    unsafe { *q }
}

// expect: ub null
pub fn case_without_provenance_moved() -> i32 {
    let x = 5i32;
    let n = (&raw const x).expose_provenance();
    let q = ptr::without_provenance::<i32>(n - 4).wrapping_add(1);
    unsafe { *q }
}

// expect: ub bounds
pub fn case_real_pointer_to_the_other() -> i32 {
    let x = 5i32; let y = 1i32;
    let n = (&raw const x).expose_provenance();
    let q = (&raw const y).with_addr(n);
    unsafe { *q }
}
