// L. Parts of a slice that overlap

// expect: ub alias
pub fn case_overlap() -> i32 {
    let mut s = [1, 2, 3];
    let p: *mut [i32] = &mut s;
    unsafe {
        let a = (&mut *p).get_unchecked_mut(0..2);
        let b = (&mut *p).get_unchecked_mut(1..3);
        b[0] = 5;
        a[1] = 6;
        b[1]
    }
}

// expect: ub alias
pub fn case_index() -> i32 {
    let mut s = [1, 2, 3];
    let p: *mut [i32] = &mut s;
    let (r, q) = (0..2, 1..);
    unsafe {
        let a = &mut (&mut *p)[r];
        let b = &mut (&mut *p)[q];
        b[0] = 5;
        a[1] = 6;
        b[1]
    }
}
