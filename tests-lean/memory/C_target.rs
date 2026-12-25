// C. `&raw *p` does not look at what `p` leads to

pub fn case_freed() -> bool {
    let p: *mut i32 = Box::into_raw(Box::new(7));
    unsafe {
        drop(Box::from_raw(p));
        let q: *const i32 = &raw const *p;
        q == p.cast_const()
    }
}

pub fn case_null() -> bool {
    let p: *mut i32 = std::ptr::null_mut();
    let q: *mut i32 = unsafe { &raw mut *p };
    q.is_null()
}

pub fn case_end_of_scope() -> bool {
    let p: *const i32;
    {
        let x: i32 = 5;
        p = &raw const x;
    }
    let q: *const i32 = unsafe { &raw const *p };
    p == q
}
