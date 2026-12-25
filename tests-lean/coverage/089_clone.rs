// 089. Ownership & Drop / Copy & Clone / Clone: let b = a.clone(); (deep copy of Box, Vec, String)

#[derive(Clone)]
struct P {
    b: Box<i32>,
    n: i32,
}

pub fn case_box() -> i32 {
    let mut a = Box::new(1);
    let b = a.clone();
    *a = 9;
    *a * 10 + *b
}

pub fn case_derived() -> i32 {
    let mut p = P {
        b: Box::new(1),
        n: 2,
    };
    let q = p.clone();
    *p.b = 7;
    *q.b * 100 + *p.b * 10 + q.n
}
