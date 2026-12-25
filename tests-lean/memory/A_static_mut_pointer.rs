// A. pointers to a static

static N: i32 = 5;
static mut X: i32 = 1;
static mut A: [i32; 3] = [1, 2, 3];
static mut HEAD: *const i32 = &raw const N;

fn x() -> *mut i32 {
    &raw mut X
}

pub fn case_write_through_pointer() -> i32 {
    unsafe {
        *x() = 7;
        *x() += 1;
        X
    }
}

pub fn case_pointer_to_element() -> i32 {
    unsafe {
        let p: *mut i32 = &raw mut A[2];
        *p = 8;
        A[2] * 10 + A[0]
    }
}

pub fn case_pointer_in_a_static() -> i32 {
    unsafe {
        let old: i32 = *HEAD;
        let n: i32 = 6;
        HEAD = &raw const n;
        old * 10 + *HEAD
    }
}
