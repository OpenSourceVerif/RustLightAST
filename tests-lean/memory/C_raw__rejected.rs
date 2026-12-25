// C. what raw pointers do not allow

unsafe fn get(p: *const i32) -> i32 {
    unsafe { *p }
}

// expect: rejected E0133
pub fn case_read_without_unsafe() -> i32 {
    let x: i32 = 5;
    let p: *const i32 = &raw const x;
    *p
}

// expect: rejected E0133
pub fn case_call_without_unsafe() -> i32 {
    let x: i32 = 5;
    get(&raw const x)
}

// expect: rejected E0594
pub fn case_write_through_const() -> i32 {
    let mut x: i32 = 5;
    let p: *const i32 = &raw mut x;
    unsafe {
        *p = 6;
    }
    x
}

// expect: rejected E0596
pub fn case_mutable_reference_from_const() -> i32 {
    let mut x: i32 = 5;
    let p: *const i32 = &raw mut x;
    let r: &mut i32 = unsafe { &mut *p };
    *r
}

// expect: rejected E0507
pub fn case_move_out() -> i32 {
    let b: Box<i32> = Box::new(5);
    let p: *const Box<i32> = &raw const b;
    let c: Box<i32> = unsafe { *p };
    *c
}

fn set(p: *mut i32) {
    unsafe {
        *p = 6;
    }
}

// expect: rejected E0308
pub fn case_const_as_mut() {
    let mut x: i32 = 5;
    let p: *const i32 = &raw mut x;
    set(p);
}

// expect: rejected E0369
pub fn case_plus() -> bool {
    let x: i32 = 5;
    let p: *const i32 = &raw const x;
    p + 1 == p
}

// expect: rejected E0606
pub fn case_cast_shared_reference_to_mut() -> bool {
    let x: i32 = 5;
    let p: *mut i32 = &x as *mut i32;
    p.is_null()
}
