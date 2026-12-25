// 063. Pattern Matching / Pattern Kind / Binding: x, mut x, ref x, ref mut x, n @ 1..=9
// part: ref

pub fn case_ref() -> i32 {
    let t = (Box::new(3), 4);
    let (ref a, b) = t;
    **a * 10 + b + *t.0
}

pub fn case_ref_mut() -> i32 {
    let mut t = (3, 4);
    {
        let (ref mut a, _) = t;
        *a = 8;
    }
    t.0
}
