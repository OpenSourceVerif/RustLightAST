// J. references to different parts of a value

struct P {
    x: i32,
    y: i32,
}

pub fn case_two_fields() -> i32 {
    let mut s: P = P { x: 1, y: 2 };
    let p: *mut P = &raw mut s;
    unsafe {
        let a: &mut i32 = &mut (*p).x;
        let b: &mut i32 = &mut (*p).y;
        *a = 3;
        *b = 4;
        *a += 1;
        *b += 1;
    }
    s.x * 10 + s.y
}

pub fn case_two_elements() -> i32 {
    let mut a: [i32; 3] = [1, 2, 3];
    let p: *mut i32 = &raw mut a as *mut i32;
    unsafe {
        let r: &mut i32 = &mut *p;
        let s: &mut i32 = &mut *p.add(2);
        *r = 5;
        *s = 6;
        *r += *s;
    }
    a[0] * 10 + a[2]
}

pub fn case_two_slices() -> i32 {
    let mut a: [i32; 4] = [1, 2, 3, 4];
    let p: *mut i32 = &raw mut a as *mut i32;
    unsafe {
        let s: &mut [i32] = std::slice::from_raw_parts_mut(p, 2);
        let t: &mut [i32] = std::slice::from_raw_parts_mut(p.add(2), 2);
        s[1] = 5;
        t[0] = 6;
        s[0] = t[0];
    }
    a[0] * 1000 + a[1] * 100 + a[2] * 10 + a[3]
}

// The pointer may go from the first element on to the others.
pub fn case_from_the_first_element() -> i32 {
    let mut a: [i32; 3] = [1, 2, 3];
    let p: *mut i32 = &mut a[0];
    unsafe {
        *p.add(1) = 5;
    }
    a[1]
}
