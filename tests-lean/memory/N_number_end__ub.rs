// A pointer made from a number leads to nothing once the storage has ended.

// expect: ub null
pub fn case_after_the_end() -> i32 {
    let p: *mut i32;
    {
        let mut x: i32 = 1;
        p = (&raw mut x as usize) as *mut i32;
    }
    unsafe { *p }
}

// expect: ub null
pub fn case_freed_block() -> i32 {
    let b: *mut i32 = Box::into_raw(Box::new(1));
    let p: *mut i32 = b as usize as *mut i32;
    unsafe { drop(Box::from_raw(b)); *p }
}

// expect: ub null
pub fn case_written_after_free() -> i32 {
    let b: *mut i32 = Box::into_raw(Box::new(1));
    let p: *mut i32 = b as usize as *mut i32;
    unsafe { drop(Box::from_raw(b)); p.write(3); }
    1
}

// expect: ub null
pub fn case_reference_after_free() -> i32 {
    let b: *mut i32 = Box::into_raw(Box::new(1));
    let p: *mut i32 = b as usize as *mut i32;
    unsafe { drop(Box::from_raw(b)); let _r: &i32 = &*p; }
    1
}

// expect: ub null
pub fn case_freed_twice() -> i32 {
    let b: *mut i32 = Box::into_raw(Box::new(1));
    let p: *mut i32 = b as usize as *mut i32;
    unsafe { drop(Box::from_raw(b)); drop(Box::from_raw(p)); }
    1
}

// expect: ub null
pub fn case_offset_after_free() -> i32 {
    let b: *mut [i32; 2] = Box::into_raw(Box::new([1, 2]));
    let p: *mut i32 = b as usize as *mut i32;
    unsafe { drop(Box::from_raw(b)); let _q: *mut i32 = p.add(1); }
    1
}
