// 090. Ownership & Drop / Drop / Scope-End Drop: { let b = Box::new(1); } (freed at })
// part: temporaries that live as long as the variable

struct P<'a>(&'a Box<i32>);

struct Q<'a> {
    r: &'a Box<i32>,
}

pub fn case_operands() -> i32 {
    let a = &Box::new(1);
    let b = (&Box::new(2), 0);
    let c = [&Box::new(3)];
    **a * 100 + **b.0 * 10 + **c[0]
}

pub fn case_structs() -> i32 {
    let p = P(&Box::new(4));
    let q = Q { r: &Box::new(5) };
    **p.0 * 10 + **q.r
}

pub fn case_branches() -> i32 {
    let a = { &Box::new(6) };
    let b = if **a > 5 { &Box::new(7) } else { &Box::new(8) };
    let c = match **b {
        7 => &Box::new(9),
        _ => a,
    };
    **a * 100 + **b * 10 + **c
}
