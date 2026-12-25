// L. a value that is missing where a pattern, an index or a closure needs it

// expect: rejected E0382
pub fn case_same_field() -> i32 {
    let t = (Box::new(1), Box::new(2));
    let (a, _) = t;
    let (b, _) = t;
    *a + *b
}

// expect: rejected E0382
pub fn case_overlapping_parts() -> i32 {
    let a = [Box::new(1), Box::new(2), Box::new(3)];
    let [_, rest @ ..] = a;
    let [first @ .., _] = a;
    *rest[0] + *first[0]
}

// expect: rejected E0382
pub fn case_all_variants() -> i32 {
    let t = (Some(5), Box::new(2));
    let (_, b) = t;
    match t {
        (Some(x), _) => x + *b,
        (None, _) => 0,
    }
}

// expect: rejected E0382
pub fn case_index_beside() -> i32 {
    let a = [Box::new(1), Box::new(2)];
    let [first, _] = a;
    let _ = a[1];
    *first
}

// expect: rejected E0382
pub fn case_closure_matches() -> i32 {
    let t = (Box::new(1), 2);
    let u = t;
    let f = || {
        let (_, _) = t;
        1
    };
    f() + u.1
}

// expect: rejected E0521
pub fn case_temporary_leaves_closure() -> i32 {
    let x = 1;
    let mut r = &x;
    let mut f = |b: Box<i32>| {
        r = &Box::new(*b);
    };
    f(Box::new(2));
    *r
}
