// C. wrong uses of Box::from_raw

// The second box is wrong before it is dropped.
// expect: ub dangling
pub fn case_twice() {
    let p: *mut i32 = Box::into_raw(Box::new(5));
    unsafe {
        drop(Box::from_raw(p));
        drop(Box::from_raw(p));
    }
}

// The box itself is dropped at the end.
// expect: ub free
pub fn case_box_still_owns() {
    let mut b: Box<i32> = Box::new(5);
    let p: *mut i32 = &raw mut *b;
    unsafe {
        drop(Box::from_raw(p));
    }
}

// expect: ub free
pub fn case_local_variable() {
    let mut x: i32 = 5;
    let p: *mut i32 = &raw mut x;
    unsafe {
        drop(Box::from_raw(p));
    }
}

// expect: ub free
pub fn case_inside_a_block() {
    let p: *mut [i32; 2] = Box::into_raw(Box::new([1, 2]));
    let q: *mut i32 = unsafe { &raw mut (*p)[1] };
    unsafe {
        drop(Box::from_raw(q));
    }
}
