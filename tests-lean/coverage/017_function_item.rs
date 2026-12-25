// 017. Types / Function / Function Item: fn add(a: i32, b: i32) -> i32, let f = add;

fn add(a: i32, b: i32) -> i32 {
    a + b
}

pub fn case_value() -> i32 {
    let f = add;
    f(1, 2) + f(3, 4)
}

pub fn case_copy() -> i32 {
    let f = add;
    let g = f;
    f(1, 1) * 10 + g(2, 2)
}
