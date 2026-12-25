// A. static memory

static N: i32 = 5;
static A: [i32; 3] = [1, 2, 3];
static mut X: i32 = 1;
static mut Y: i32 = 1;

fn set(p: *mut i32) {
    unsafe {
        *p = 6;
    }
}

// expect: ub readonly
pub fn case_write_to_static() -> i32 {
    let p: *mut i32 = &raw const N as *mut i32;
    unsafe {
        *p = 6;
    }
    N
}

// expect: ub readonly
pub fn case_write_to_constant() -> i32 {
    let r: &'static i32 = &5;
    set(r as *const i32 as *mut i32);
    *r
}

// expect: ub bounds
pub fn case_read_past_the_end() -> i32 {
    let p: *const i32 = &raw const A[0];
    unsafe { *p.add(3) }
}

// expect: ub free
pub fn case_free_static() {
    let p: *mut i32 = &raw mut X;
    unsafe {
        drop(Box::from_raw(p));
    }
}

fn set_y() {
    unsafe {
        Y = 2;
    }
}

// expect: ub alias
pub fn case_written_while_borrowed() -> i32 {
    let r: &i32 = unsafe { &*(&raw const Y) };
    set_y();
    *r
}
