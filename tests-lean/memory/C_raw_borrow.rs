// C. raw pointers from &raw, to variables, fields and elements

fn set(p: *mut i32, x: i32) {
    unsafe {
        *p = x;
    }
}

fn swap(p: *mut i32, q: *mut i32) {
    unsafe {
        let t: i32 = *p;
        *p = *q;
        *q = t;
    }
}

fn same(p: *mut i32) -> *mut i32 {
    p
}

pub fn case_write() -> i32 {
    let mut x: i32 = 5;
    let p: *mut i32 = &raw mut x;
    unsafe {
        *p = 6;
        *p += 1;
    }
    x
}

// A pointer does not keep the variable from being used.
pub fn case_variable_changes() -> i32 {
    let mut x: i32 = 5;
    let p: *mut i32 = &raw mut x;
    let a: i32 = unsafe { *p };
    x = 6;
    let b: i32 = unsafe { *p };
    a * 10 + b
}

pub fn case_to_functions() -> i32 {
    let mut x: i32 = 1;
    let mut y: i32 = 2;
    set(&raw mut x, 7);
    swap(same(&raw mut x), &raw mut y);
    x * 10 + y
}

pub fn case_pointer_to_a_pointer() -> i32 {
    let mut x: i32 = 1;
    let mut y: i32 = 2;
    let mut p: *mut i32 = &raw mut x;
    let pp: *mut *mut i32 = &raw mut p;
    unsafe {
        **pp = 5;
        *pp = &raw mut y;
        *p = 6;
    }
    x * 10 + y
}

struct P {
    x: i32,
    y: i32,
}

pub fn case_field_of_the_target() -> i32 {
    let mut s: P = P { x: 1, y: 2 };
    let p: *mut P = &raw mut s;
    unsafe {
        (*p).y = 7;
        (*p).x * 10 + s.y
    }
}

pub fn case_pointer_to_field() -> i32 {
    let mut s: P = P { x: 1, y: 2 };
    let p: *mut P = &raw mut s;
    unsafe {
        let q: *mut i32 = &raw mut (*p).y;
        *q = 8;
    }
    s.x * 10 + s.y
}

pub fn case_pointer_to_element() -> i32 {
    let mut a: [i32; 3] = [1, 2, 3];
    let i: usize = 1;
    let p: *mut i32 = &raw mut a[i];
    let q: *mut [i32; 3] = &raw mut a;
    unsafe {
        *p = 5;
        (*q)[2] = 6;
    }
    a[0] * 100 + a[1] * 10 + a[2]
}
