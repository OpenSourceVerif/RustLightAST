// J. references to parts of a value that overlap

struct P {
    x: i32,
    y: i32,
}

// expect: ub alias
pub fn case_same_field() -> i32 {
    let mut s: P = P { x: 1, y: 2 };
    let p: *mut P = &raw mut s;
    unsafe {
        let a: &mut i32 = &mut (*p).y;
        let b: &mut i32 = &mut (*p).y;
        *a = 3;
        *b = 4;
    }
    s.x * 10 + s.y
}

// The slices share the element 1.
// expect: ub alias
pub fn case_two_slices() -> i32 {
    let mut a: [i32; 4] = [1, 2, 3, 4];
    let p: *mut i32 = &raw mut a as *mut i32;
    unsafe {
        let s: &mut [i32] = std::slice::from_raw_parts_mut(p, 2);
        let t: &mut [i32] = std::slice::from_raw_parts_mut(p.add(1), 2);
        s[1] = 5;
        t[0] = 6;
    }
    a[1]
}
