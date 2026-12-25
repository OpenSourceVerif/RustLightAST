// J. & and raw pointers

pub fn case_only_reads() -> i32 {
    let mut x: i32 = 5;
    let p: *mut i32 = &raw mut x;
    let r: &i32 = unsafe { &*p };
    let a: i32 = *r;
    let b: i32 = unsafe { *p };
    a * 100 + b * 10 + *r
}

pub fn case_write_after_the_last_use() -> i32 {
    let mut x: i32 = 5;
    let p: *mut i32 = &raw mut x;
    let r: &i32 = unsafe { &*p };
    let a: i32 = *r;
    unsafe {
        *p = 6;
    }
    a * 10 + x
}
