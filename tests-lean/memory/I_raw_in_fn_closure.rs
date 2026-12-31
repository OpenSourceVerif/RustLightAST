// A closure that is only an `Fn` gets itself by a shared reference. So a borrow of a raw pointer that it has
// captured does not count, also if it is `move`.

pub fn case_write() -> u64 {
    let p: *mut u64 = Box::into_raw(Box::new(3u64));
    let f = move || {
        let g = || p as usize;
        unsafe { *p = 7; }
        g();
        unsafe { *p }
    };
    let x = f();
    unsafe { drop(Box::from_raw(p)); }
    x
}

pub fn case_reference() -> u64 {
    let p: *mut u64 = Box::into_raw(Box::new(3u64));
    let f = move || {
        let r = &p;
        unsafe { *p = 7; }
        unsafe { **r }
    };
    let x = f();
    unsafe { drop(Box::from_raw(p)); }
    x
}

pub fn case_boxed() -> u64 {
    let p: *mut (u64, u64) = Box::into_raw(Box::new((1, 2)));
    let f: Box<dyn Fn() -> u64> = Box::new(move || {
        let g = || unsafe { (*p).0 = 5; };
        unsafe { (*p).1 = 65; }
        g();
        unsafe { (*p).0 + (*p).1 }
    });
    let x = f();
    unsafe { drop(Box::from_raw(p)); }
    x
}
