// J. references as parameters

fn write_then_read(r: &mut i32, _p: *mut i32) -> i32 {
    *r = 1;
    *r
}

fn both_read(r: &i32, p: *const i32) -> i32 {
    *r * 10 + unsafe { *p }
}

fn free(r: &i32, p: *mut i32) -> i32 {
    let x: i32 = *r;
    unsafe {
        *p = x + 1;
    }
    x
}

// The pointer is used when the function has returned.
pub fn case_pointer_after_the_call() -> i32 {
    let mut x: i32 = 0;
    let p: *mut i32 = &raw mut x;
    let a: i32 = write_then_read(unsafe { &mut *p }, p);
    unsafe {
        *p += 1;
    }
    a * 10 + x
}

pub fn case_reads() -> i32 {
    let x: i32 = 4;
    let p: *const i32 = &raw const x;
    both_read(&x, p)
}

pub fn case_pointer_to_something_else() -> i32 {
    let x: i32 = 4;
    let mut y: i32 = 0;
    free(&x, &raw mut y) * 10 + y
}

// The reference is not a parameter here, and not used any more.
pub fn case_not_a_parameter() -> i32 {
    let mut x: i32 = 0;
    let p: *mut i32 = &raw mut x;
    let _r: &mut i32 = unsafe { &mut *p };
    unsafe {
        *p = 5;
    }
    x
}
