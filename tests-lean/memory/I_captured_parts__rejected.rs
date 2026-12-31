// An `if let` in a closure captures all of the place that it looks at.
// expect: rejected E0382
pub fn case_if_let_moves_all() -> usize {
    let p = (Some(String::from("a")), String::from("bc"));
    let f = || if let (Some(x), _) = p { x.len() } else { 0 };
    let n = f();
    n * 10 + p.1.len()
}

// expect: rejected E0373
pub fn case_if_let_borrows_the_reference() -> u32 {
    fn make<'a>(o: &'a mut Option<u32>) -> Box<dyn FnMut() + 'a> { Box::new(|| if let Some(x) = o { *x += 1; }) }
    let mut o = Some(8);
    make(&mut o)();
    o.unwrap()
}

// expect: rejected E0506
pub fn case_behind_a_raw_pointer() -> u32 {
    let mut x = (1, 2);
    let p = &raw mut x;
    let f = || unsafe { (*p).0 += 1; (*p).0 };
    f();
    unsafe { (*p).0 += 10; }
    f()
}
