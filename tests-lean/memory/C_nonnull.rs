// C. NonNull

use std::ptr::NonNull;

pub fn case_read_and_write() -> i32 {
    let mut x: i32 = 5;
    let p: NonNull<i32> = unsafe { NonNull::new_unchecked(&raw mut x) };
    unsafe {
        *p.as_ptr() = 6;
        *p.as_ptr()
    }
}

pub fn case_references() -> i32 {
    let mut x: i32 = 5;
    let mut p: NonNull<i32> = NonNull::from(&mut x);
    unsafe {
        *p.as_mut() += 1;
        *p.as_ref()
    }
}

pub fn case_new() -> bool {
    let mut x: i32 = 5;
    let p: Option<NonNull<i32>> = NonNull::new(&raw mut x);
    let q: Option<NonNull<i32>> = NonNull::new(std::ptr::null_mut());
    p.is_some() && q.is_none()
}
