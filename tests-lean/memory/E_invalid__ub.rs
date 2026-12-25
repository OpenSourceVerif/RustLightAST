// E. values that the type does not have

#[derive(Clone, Copy)]
#[repr(u8)]
enum E {
    A,
    B,
}

// expect: ub invalid
pub fn case_bool() -> bool {
    let x: u8 = 2;
    let p: *const bool = &raw const x as *const bool;
    unsafe { *p }
}

// expect: ub invalid
pub fn case_bool_by_transmute() -> bool {
    let x: u8 = 3;
    unsafe { std::mem::transmute::<u8, bool>(x) }
}

// expect: ub invalid
pub fn case_enum() -> i32 {
    let x: u8 = 2;
    let p: *const E = &raw const x as *const E;
    let e: E = unsafe { *p };
    match e {
        E::A => 0,
        E::B => 1,
    }
}
