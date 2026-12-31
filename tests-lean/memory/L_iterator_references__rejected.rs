// L. Iterators over a `&mut` of an iterator and the borrow checker
// expect: rejected E0499
pub fn case_used_while_borrowed() -> i32 {
    let v = vec![1, 2];
    let mut it = v.iter();
    let mut m = (&mut it).map(|x| *x);
    let a = it.next().copied().unwrap();
    a + m.next().unwrap()
}

// expect: rejected E0597
pub fn case_outlives_the_iterator() -> i32 {
    let v = vec![1, 2];
    let mut m;
    {
        let mut it = v.iter();
        m = (&mut it).map(|x| *x);
    }
    m.next().unwrap()
}

// expect: rejected E0596
pub fn case_not_mutable() -> usize {
    let v = vec![1, 2];
    let it = v.iter();
    (&mut it).count()
}
