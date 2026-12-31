// L. Ranges as arguments and as indices: moves and borrows

struct Part {
    range: std::ops::Range<usize>,
    bytes: Vec<u8>,
}

// expect: rejected E0382
pub fn case_moved() -> usize {
    let s = [1, 2, 3];
    let r = 1..2;
    let n = s[r].len();
    n + s[r].len()
}

// expect: rejected E0507
pub fn case_field() -> usize {
    fn get(p: &Part) -> &[u8] {
        &p.bytes[p.range]
    }
    get(&Part { range: 0..1, bytes: vec![1] }).len()
}

// expect: rejected E0502
pub fn case_index() -> i32 {
    let mut v = vec![1, 2, 3];
    let r = 0..2;
    let t = &v[r];
    v.push(1);
    t[0]
}

// expect: rejected E0502
pub fn case_index_mut() -> i32 {
    let mut v = vec![1, 2, 3];
    let r = 0..2;
    let t = &mut v[r];
    let n = v[2];
    t[0] = n;
    v[0]
}

// expect: rejected E0502
pub fn case_get() -> i32 {
    let mut v = vec![1, 2, 3];
    let t = v.get(0..2).unwrap();
    v.push(1);
    t[0]
}

// expect: rejected E0499
pub fn case_get_unchecked_mut() -> i32 {
    let mut v = [1, 2, 3];
    let (a, b) = unsafe { (v.get_unchecked_mut(0..1), v.get_unchecked_mut(1..3)) };
    a[0] = b[0];
    v[0]
}

// expect: rejected E0596
pub fn case_immutable() -> i32 {
    let v = vec![1, 2, 3];
    let r = 0..2;
    v[r][0] = 1;
    v[0]
}
