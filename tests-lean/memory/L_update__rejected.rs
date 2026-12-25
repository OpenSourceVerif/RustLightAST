// L. what `S { a: x, ..e }` moves

struct S {
    n: i32,
    b: Box<i32>,
    v: Vec<i32>,
}

// expect: rejected E0382
pub fn case_moved_field() -> i32 {
    let s = S { n: 1, b: Box::new(2), v: vec![3, 4] };
    let t = S { b: Box::new(5), ..s };
    t.n + s.v[0]
}

// expect: rejected E0382
pub fn case_moved_whole() -> i32 {
    let s = S { n: 1, b: Box::new(2), v: vec![3, 4] };
    let t = S { n: 2, ..s };
    drop(s);
    t.n
}

// expect: rejected E0507
pub fn case_out_of_reference() -> i32 {
    let s = S { n: 1, b: Box::new(2), v: vec![3, 4] };
    let r = &s;
    let t = S { n: 2, v: Vec::new(), ..*r };
    t.n
}

struct D {
    n: i32,
    b: Box<i32>,
}

impl Drop for D {
    fn drop(&mut self) {}
}

// expect: rejected E0509
pub fn case_out_of_drop() -> i32 {
    let d = D { n: 1, b: Box::new(2) };
    let e = D { n: 2, ..d };
    e.n + *e.b
}

struct T {
    n: i32,
    b: Box<i32>,
    v: Vec<i32>,
}

// expect: rejected E0308
pub fn case_other_struct() -> i32 {
    let t = T { n: 1, b: Box::new(2), v: Vec::new() };
    let s = S { n: 2, ..t };
    s.n
}

// expect: rejected E0308
pub fn case_other_value() -> i32 {
    let s = S { n: 2, ..T { n: 1, b: Box::new(2), v: Vec::new() } };
    s.n
}
