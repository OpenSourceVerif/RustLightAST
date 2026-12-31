// expect: ub alias
pub fn case_same_index_twice() -> u32 {
    let mut a = [1u32, 2, 3];
    let [x, y] = unsafe { a.get_disjoint_unchecked_mut([1, 1]) };
    *x = 4;
    *y
}

// expect: ub alias
pub fn case_chunk_after_a_write() -> u32 {
    let mut a = [1u32, 2, 3, 4];
    let p = a.as_mut_ptr();
    let mut it = unsafe { std::slice::from_raw_parts_mut(p, 4) }.chunks_mut(2);
    let first = it.next().unwrap();
    unsafe { *p.add(1) = 9; }
    first[1]
}

// expect: ub other
pub fn case_index_outside() -> u32 {
    let mut a = [1u32, 2, 3];
    let [x, _] = unsafe { a.get_disjoint_unchecked_mut([3, 0]) };
    *x
}

// expect: ub bounds
pub fn case_flattened_too_long() -> u32 {
    let a = [[1u32, 2], [3, 4]];
    let s = unsafe { std::slice::from_raw_parts(a.as_ptr(), 3) };
    s.as_flattened()[5]
}

// expect: ub other
pub fn case_get_unchecked_outside() -> u32 { *unsafe { [1u32, 2].get_unchecked(2) } }

// expect: ub other
pub fn case_get_unchecked_range_outside() -> usize { unsafe { [1u32, 2].get_unchecked(1..3) }.len() }

// expect: ub other
pub fn case_get_unchecked_mut_outside() {
    let mut v = vec![1u32, 2];
    unsafe { v.set_len(1); *v.get_unchecked_mut(1) = 3; }
}
