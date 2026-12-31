// L. The methods of iterators: moves and borrows

// expect: rejected E0382
pub fn case_after_count() -> usize {
    let it = vec![1].into_iter();
    let n = it.count();
    n + it.len()
}

// expect: rejected E0382
pub fn case_range_after_for() -> usize {
    let r = 0..3;
    let mut n = 0;
    for i in r {
        n += i;
    }
    n + r.start
}

// expect: rejected E0596
pub fn case_immutable() -> bool {
    let it = 0..3;
    it.any(|x| x == 1)
}

// expect: rejected E0502
pub fn case_enumerate() -> i32 {
    let mut v = vec![1, 2];
    let mut e = v.iter().enumerate();
    let (_, x) = e.next().unwrap();
    v.push(1);
    *x
}

// expect: rejected E0502
pub fn case_map() -> i32 {
    let mut v = vec![1, 2];
    let mut e = v.iter().map(|x| x);
    let x = e.next().unwrap();
    v.push(1);
    *x
}

// expect: rejected E0499
pub fn case_rev_mut() -> i32 {
    let mut v = vec![1, 2];
    let mut e = v.iter_mut().rev();
    let x = e.next().unwrap();
    v.push(1);
    *x
}

// expect: rejected E0502
pub fn case_collect() -> i32 {
    let mut v = vec![1, 2];
    let w: Vec<&i32> = v.iter().collect();
    v.push(1);
    *w[0]
}

// expect: rejected E0502
pub fn case_fold() -> i32 {
    let mut v = vec![1, 5, 2];
    let m = v.iter().fold(&0, |a, b| if a > b { a } else { b });
    v.push(1);
    *m
}

// expect: rejected E0502
pub fn case_for_each() -> usize {
    let mut v = vec![1, 2];
    v.iter().for_each(|x| v.push(*x));
    v.len()
}

// expect: rejected E0506
pub fn case_captured_by_map() -> i32 {
    let mut n = 0;
    let v = vec![1, 2];
    let mut m = v.iter().map(|x| {
        n += 1;
        x + n
    });
    n = 3;
    m.next().unwrap()
}

// expect: rejected E0597
pub fn case_vector_ended() -> usize {
    let r;
    {
        let v = vec![1];
        r = v.iter().rev();
    }
    r.count()
}
