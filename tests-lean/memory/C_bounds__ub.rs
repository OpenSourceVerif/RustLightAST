// C. pointers outside of their memory, and without memory

// expect: ub bounds
pub fn case_read_behind_the_end() -> i32 {
    let a: [i32; 3] = [1, 2, 3];
    let p: *const i32 = &raw const a as *const i32;
    unsafe { *p.add(3) }
}

// expect: ub bounds
pub fn case_behind_a_variable() -> i32 {
    let x: i32 = 1;
    let p: *const i32 = &raw const x;
    unsafe { *p.add(1) }
}

// The addition itself is not allowed, the pointer is not read.
// expect: ub bounds
pub fn case_add_too_much() -> bool {
    let a: [i32; 3] = [1, 2, 3];
    let p: *const i32 = &raw const a as *const i32;
    let q: *const i32 = unsafe { p.add(4) };
    p == q
}

// The addition is allowed, the read is not.
// expect: ub bounds
pub fn case_wrapping_add() -> i32 {
    let a: [i32; 3] = [1, 2, 3];
    let p: *const i32 = &raw const a as *const i32;
    let q: *const i32 = p.wrapping_add(4);
    unsafe { *q }
}

// expect: ub bounds
pub fn case_distance_between_two_arrays() -> isize {
    let a: [i32; 3] = [1, 2, 3];
    let b: [i32; 3] = [1, 2, 3];
    let p: *const i32 = &raw const a as *const i32;
    let q: *const i32 = &raw const b as *const i32;
    unsafe { p.offset_from(q) }
}

// expect: ub null
pub fn case_read_null() -> i32 {
    let p: *const i32 = std::ptr::null();
    unsafe { *p }
}

// expect: ub null
pub fn case_reference_from_null() {
    let p: *const i32 = std::ptr::null();
    let _r: &i32 = unsafe { &*p };
}

// expect: ub null
pub fn case_address_from_a_number() -> i32 {
    let p: *const i32 = 16usize as *const i32;
    unsafe { *p }
}
