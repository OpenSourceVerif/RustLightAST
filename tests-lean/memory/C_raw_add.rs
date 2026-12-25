// C. pointer arithmetic

pub fn case_add() -> i32 {
    let a: [i32; 4] = [1, 2, 3, 4];
    let p: *const i32 = &raw const a as *const i32;
    unsafe { *p * 100 + *p.add(1) * 10 + *p.add(3) }
}

pub fn case_sub() -> i32 {
    let a: [i32; 4] = [1, 2, 3, 4];
    let p: *const i32 = &raw const a as *const i32;
    unsafe {
        let q: *const i32 = p.add(3);
        *q.sub(1)
    }
}

pub fn case_offset() -> i32 {
    let a: [i32; 4] = [1, 2, 3, 4];
    let p: *const i32 = &raw const a as *const i32;
    unsafe {
        let q: *const i32 = p.offset(2);
        *q * 10 + *q.offset(-1)
    }
}

pub fn case_offset_from() -> isize {
    let a: [i32; 4] = [1, 2, 3, 4];
    let p: *const i32 = &raw const a as *const i32;
    unsafe {
        let q: *const i32 = p.add(3);
        q.offset_from(p) * 10 + p.offset_from(q)
    }
}

// The address behind the last element is allowed, as long as it is not read.
pub fn case_until_the_end() -> i32 {
    let a: [i32; 4] = [1, 2, 3, 4];
    let mut p: *const i32 = &raw const a as *const i32;
    let mut n: i32 = 0;
    unsafe {
        let end: *const i32 = p.add(4);
        while p != end {
            n = n * 10 + *p;
            p = p.add(1);
        }
    }
    n
}

// wrapping_add may leave the array and come back.
pub fn case_wrapping_add() -> i32 {
    let a: [i32; 4] = [1, 2, 3, 4];
    let p: *const i32 = &raw const a as *const i32;
    let q: *const i32 = p.wrapping_add(9).wrapping_sub(8);
    unsafe { *q }
}
