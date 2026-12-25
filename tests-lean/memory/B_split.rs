// B. split_at_mut

pub fn case_both_halves() -> i32 {
    let mut a: [i32; 4] = [1, 2, 3, 4];
    let (l, r) = a.split_at_mut(2);
    l[0] = r[1];
    r[0] = l[1];
    a[0] * 1000 + a[1] * 100 + a[2] * 10 + a[3]
}

pub fn case_past_the_end() -> usize {
    let mut a: [i32; 3] = [1, 2, 3];
    let i: usize = 4;
    let (l, _r) = a.split_at_mut(i);
    l.len()
}
