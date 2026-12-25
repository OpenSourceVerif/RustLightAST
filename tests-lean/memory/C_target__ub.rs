// C. places that have to be there, although nothing is read

// expect: ub dangling
pub fn case_reference() -> bool {
    let p: *mut i32 = Box::into_raw(Box::new(7));
    unsafe {
        let r: &mut i32 = &mut *p;
        drop(Box::from_raw(p));
        let q: *mut i32 = &raw mut *r;
        q == p
    }
}

// expect: ub dangling
pub fn case_reference_copied() {
    let p: *mut i32 = Box::into_raw(Box::new(7));
    unsafe {
        let r: &i32 = &*p;
        drop(Box::from_raw(p));
        let _q: &i32 = r;
    }
}

// expect: ub dangling
pub fn case_field() -> bool {
    let p: *mut (i32, i32) = Box::into_raw(Box::new((7, 8)));
    unsafe {
        drop(Box::from_raw(p));
        let q: *const i32 = &raw const (*p).1;
        q.is_null()
    }
}
