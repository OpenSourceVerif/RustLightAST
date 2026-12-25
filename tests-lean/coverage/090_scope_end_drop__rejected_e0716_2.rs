// 090. Ownership & Drop / Drop / Scope-End Drop: { let b = Box::new(1); } (freed at })
// expect: rejected E0716

fn id(r: &i32) -> &i32 {
    r
}

pub fn case_end_of_block() -> i32 {
    let x = *{ id(&*Box::new(4)) };
    x
}
