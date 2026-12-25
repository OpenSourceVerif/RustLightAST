// J. &mut and raw pointers

pub fn case_one_after_the_other() -> i32 {
    let mut x: i32 = 0;
    let p: *mut i32 = &raw mut x;
    unsafe {
        let a: &mut i32 = &mut *p;
        *a = 1;
        let b: &mut i32 = &mut *p;
        *b += 2;
    }
    x
}

// Two &mut exist, but only a is used.
pub fn case_second_not_used() -> i32 {
    let mut x: i32 = 0;
    let p: *mut i32 = &raw mut x;
    unsafe {
        let a: &mut i32 = &mut *p;
        let _b: &mut i32 = &mut *p;
        *a = 1;
        *a += 1;
    }
    x
}

// A &mut that has not written yet does not mind reads of others.
pub fn case_read_before_the_first_write() -> i32 {
    let mut x: i32 = 5;
    let p: *mut i32 = &raw mut x;
    unsafe {
        let a: &mut i32 = &mut *p;
        let y: i32 = *p;
        *a = 6;
        y * 10 + *a
    }
}

// After the read through p the reference a can still read.
pub fn case_read_after_the_write() -> i32 {
    let mut x: i32 = 5;
    let p: *mut i32 = &raw mut x;
    unsafe {
        let a: &mut i32 = &mut *p;
        *a = 6;
        let y: i32 = *p;
        y * 10 + *a
    }
}

// The pointer comes from a, and both are used in turn.
pub fn case_pointer_from_the_reference() -> i32 {
    let mut x: i32 = 0;
    let a: &mut i32 = &mut x;
    let p: *mut i32 = &raw mut *a;
    *a = 1;
    unsafe {
        *p += 1;
    }
    *a += 1;
    unsafe {
        *p += 1;
    }
    *a
}

pub fn case_variable_and_raw_borrow() -> i32 {
    let mut x: i32 = 0;
    let p: *mut i32 = &raw mut x;
    x = 1;
    unsafe {
        *p += 1;
    }
    x += 1;
    unsafe {
        *p += 1;
    }
    x
}
