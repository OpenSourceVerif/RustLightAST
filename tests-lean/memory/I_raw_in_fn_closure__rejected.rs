// A closure that changes what it has captured gets itself by `&mut`: there a borrow of the raw pointer counts.

// expect: rejected E0506
pub fn case_mutable_closure() -> u64 {
    let p: *mut u64 = Box::into_raw(Box::new(3u64));
    let mut n = 0u64;
    let mut f = move || {
        n += 1;
        let r = &p;
        unsafe { *p = 7; }
        unsafe { **r + n }
    };
    f()
}

// expect: rejected E0506
pub fn case_no_closure() -> u64 {
    let p: *mut u64 = Box::into_raw(Box::new(3u64));
    let r = &p;
    unsafe { *p = 7; }
    unsafe { **r }
}
