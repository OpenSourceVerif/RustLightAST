// J. &mut and raw pointers

// expect: ub alias
pub fn case_in_turn() -> i32 {
    let mut x: i32 = 0;
    let p: *mut i32 = &raw mut x;
    unsafe {
        let a: &mut i32 = &mut *p;
        *a = 1;
        let b: &mut i32 = &mut *p;
        *b += 2;
        *a += 3;
    }
    x
}

// expect: ub alias
pub fn case_second_used_after_the_first() -> i32 {
    let mut x: i32 = 0;
    let p: *mut i32 = &raw mut x;
    unsafe {
        let a: &mut i32 = &mut *p;
        let b: &mut i32 = &mut *p;
        *a = 1;
        *b = 2;
    }
    x
}

// expect: ub alias
pub fn case_written_by_the_pointer() -> i32 {
    let mut x: i32 = 0;
    let p: *mut i32 = &raw mut x;
    unsafe {
        let a: &mut i32 = &mut *p;
        *a = 1;
        *p = 2;
        *a
    }
}

// The read through p takes from a the right to write.
// expect: ub alias
pub fn case_write_after_a_read_of_others() -> i32 {
    let mut x: i32 = 5;
    let p: *mut i32 = &raw mut x;
    unsafe {
        let a: &mut i32 = &mut *p;
        *a = 6;
        let y: i32 = *p;
        *a = 7;
        y
    }
}

// The pointer comes from a temporary &mut, and x is written besides it.
// expect: ub alias
pub fn case_variable_and_coerced_borrow() -> i32 {
    let mut x: i32 = 0;
    let p: *mut i32 = &mut x;
    x = 1;
    unsafe {
        *p += 1;
    }
    x
}
