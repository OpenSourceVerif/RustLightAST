// A `Vec` copies its elements as bytes, if they are `Copy` or only move
#[repr(C)]
#[derive(Clone, Copy)]
pub struct P { a: u8, b: u16 }

// expect: u8 7
pub fn case_reserve() -> u8 {
    let mut v: Vec<P> = vec![P { a: 1, b: 2 }];
    unsafe {
        *(v.as_mut_ptr() as *mut u8).add(1) = 7;
        v.reserve(100);
        *(v.as_ptr() as *const u8).add(1)
    }
}

// expect: u8 3
pub fn case_reserve_not_a_value() -> u8 {
    let mut v: Vec<bool> = vec![true, false];
    unsafe {
        *(v.as_mut_ptr() as *mut u8) = 3;
        v.reserve(100);
        *(v.as_ptr() as *const u8)
    }
}

// expect: u8 7
pub fn case_insert() -> u8 {
    let mut v: Vec<P> = vec![P { a: 1, b: 2 }];
    unsafe {
        *(v.as_mut_ptr() as *mut u8).add(1) = 7;
        v.insert(0, P { a: 3, b: 4 });
        *(v.as_ptr() as *const u8).add(5)
    }
}

// expect: u8 7
pub fn case_remove() -> u8 {
    let mut v: Vec<P> = vec![P { a: 1, b: 2 }, P { a: 3, b: 4 }];
    unsafe {
        *(v.as_mut_ptr() as *mut u8).add(5) = 7;
        let _o: P = v.remove(0);
        *(v.as_ptr() as *const u8).add(1)
    }
}

// expect: u8 7
pub fn case_swap_remove() -> u8 {
    let mut v: Vec<P> = vec![P { a: 1, b: 2 }, P { a: 3, b: 4 }];
    unsafe {
        *(v.as_mut_ptr() as *mut u8).add(5) = 7;
        let _o: P = v.swap_remove(0);
        *(v.as_ptr() as *const u8).add(1)
    }
}

// expect: u8 7
pub fn case_clone() -> u8 {
    let mut v: Vec<P> = vec![P { a: 1, b: 2 }];
    unsafe {
        *(v.as_mut_ptr() as *mut u8).add(1) = 7;
        let w: Vec<P> = v.clone();
        *(w.as_ptr() as *const u8).add(1)
    }
}

// expect: u8 7
pub fn case_extend() -> u8 {
    let mut v: Vec<P> = vec![P { a: 1, b: 2 }];
    let mut w: Vec<P> = Vec::new();
    unsafe {
        *(v.as_mut_ptr() as *mut u8).add(1) = 7;
        w.extend_from_slice(&v);
        *(w.as_ptr() as *const u8).add(1)
    }
}
