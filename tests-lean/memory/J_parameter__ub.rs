// J. references as parameters are protected until the function returns

fn write_beside_mutable(_r: &mut i32, p: *mut i32) {
    unsafe {
        *p = 5;
    }
}

fn write_beside_shared(r: &i32, p: *mut i32) -> i32 {
    let x: i32 = *r;
    unsafe {
        *p = 5;
    }
    x
}

fn read_after_write(r: &mut i32, p: *mut i32) -> i32 {
    *r = 5;
    unsafe { *p }
}

fn write_after_read(r: &mut i32, p: *mut i32) -> i32 {
    let x: i32 = unsafe { *p };
    *r = 5;
    x
}

fn free(_r: &mut i32, p: *mut i32) {
    unsafe {
        drop(Box::from_raw(p));
    }
}

// The reference is never used.
// expect: ub alias
pub fn case_write_beside_mutable() -> i32 {
    let mut x: i32 = 0;
    let p: *mut i32 = &raw mut x;
    write_beside_mutable(unsafe { &mut *p }, p);
    x
}

// expect: ub alias
pub fn case_write_beside_shared() -> i32 {
    let mut x: i32 = 0;
    let p: *mut i32 = &raw mut x;
    write_beside_shared(unsafe { &*p }, p)
}

// expect: ub alias
pub fn case_read_after_write() -> i32 {
    let mut x: i32 = 0;
    let p: *mut i32 = &raw mut x;
    read_after_write(unsafe { &mut *p }, p)
}

// Allowed for a reference that is not a parameter.
// expect: ub alias
pub fn case_write_after_read() -> i32 {
    let mut x: i32 = 0;
    let p: *mut i32 = &raw mut x;
    write_after_read(unsafe { &mut *p }, p)
}

// expect: ub alias
pub fn case_freed_during_the_call() {
    let p: *mut i32 = Box::into_raw(Box::new(5));
    free(unsafe { &mut *p }, p);
}
