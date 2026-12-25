// 086. Ownership & Drop / Move / Partial Move: let n = p.name; (the other fields of p are still usable)

struct P {
    name: Box<i32>,
    age: i32,
    other: Box<i32>,
}

pub fn case_fields() -> i32 {
    let p = P {
        name: Box::new(1),
        age: 2,
        other: Box::new(3),
    };
    let n = p.name;
    *n * 100 + p.age * 10 + *p.other
}

pub fn case_by_pattern() -> i32 {
    let p = P {
        name: Box::new(1),
        age: 2,
        other: Box::new(3),
    };
    let P { name, .. } = p;
    *name * 10 + *p.other
}

pub fn case_put_back() -> i32 {
    let mut p = P {
        name: Box::new(1),
        age: 2,
        other: Box::new(3),
    };
    let n = p.name;
    p.name = Box::new(*n + 5);
    let q = p;
    *q.name
}
