// C. pointers to memory that is gone

fn local() -> *const i32 {
    let x: i32 = 5;
    let p: *const i32 = &raw const x;
    p
}

fn number() -> i32 {
    5
}

fn address(r: &i32) -> *const i32 {
    r
}

// expect: ub dangling
pub fn case_scope_ended() -> i32 {
    let p: *const i32 = {
        let x: i32 = 5;
        &raw const x
    };
    unsafe { *p }
}

// expect: ub dangling
pub fn case_function_returned() -> i32 {
    let p: *const i32 = local();
    unsafe { *p }
}

// expect: ub dangling
pub fn case_temporary() -> i32 {
    let p: *const i32 = address(&number());
    unsafe { *p }
}

// Each iteration has a new x.
// expect: ub dangling
pub fn case_last_iteration() -> i32 {
    let mut p: *const i32 = std::ptr::null();
    let mut i: i32 = 0;
    let mut n: i32 = 0;
    while i < 2 {
        if i == 1 {
            n = unsafe { *p };
        }
        let x: i32 = i;
        p = &raw const x;
        i += 1;
    }
    n
}

// expect: ub dangling
pub fn case_read_freed_block() -> i32 {
    let p: *mut i32 = Box::into_raw(Box::new(5));
    unsafe {
        drop(Box::from_raw(p));
        *p
    }
}

// expect: ub dangling
pub fn case_box_dropped() -> i32 {
    let b: Box<i32> = Box::new(5);
    let p: *const i32 = &raw const *b;
    drop(b);
    unsafe { *p }
}

// A reference must point to something, also when it is not read.
// expect: ub dangling
pub fn case_reference_to_freed_block() {
    let p: *mut i32 = Box::into_raw(Box::new(5));
    unsafe {
        drop(Box::from_raw(p));
        let _r: &i32 = &*p;
    }
}
