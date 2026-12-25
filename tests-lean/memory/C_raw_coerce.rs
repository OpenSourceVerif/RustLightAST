// C. raw pointers from references, casts

fn get(p: *const i32) -> i32 {
    unsafe { *p }
}

fn set(p: *mut i32, x: i32) {
    unsafe {
        *p = x;
    }
}

pub fn case_from_shared_reference() -> i32 {
    let x: i32 = 5;
    let p: *const i32 = &x;
    get(p) * 10 + get(&x)
}

pub fn case_from_mutable_reference() -> i32 {
    let mut x: i32 = 5;
    let p: *mut i32 = &mut x;
    unsafe {
        *p += 1;
    }
    set(&mut x, x + 1);
    x
}

pub fn case_cast_of_a_reference() -> i32 {
    let mut x: i32 = 5;
    let r: &mut i32 = &mut x;
    let p: *mut i32 = r as *mut i32;
    unsafe {
        *p = 7;
    }
    let q: *const i32 = &x as *const i32;
    get(q)
}

// Allowed, because the pointer comes from a mutable borrow.
pub fn case_const_to_mut() -> i32 {
    let mut x: i32 = 5;
    let p: *const i32 = &raw mut x;
    set(p as *mut i32, 8);
    x
}

pub fn case_back_to_references() -> i32 {
    let mut x: i32 = 5;
    let p: *mut i32 = &raw mut x;
    let r: &mut i32 = unsafe { &mut *p };
    *r += 1;
    let s: &i32 = unsafe { &*p };
    *s
}
