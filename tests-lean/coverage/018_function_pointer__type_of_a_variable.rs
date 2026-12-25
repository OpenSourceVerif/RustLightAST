// 018. Types / Function / Function Pointer: fn(i32, i32) -> i32, let f: fn(i32, i32) -> i32 = add;
// part: type of a variable

fn add(a: i32, b: i32) -> i32 {
    a + b
}

fn sub(a: i32, b: i32) -> i32 {
    a - b
}

fn twice(f: fn(i32, i32) -> i32, x: i32) -> i32 {
    f(x, x)
}

pub fn case_annotation() -> i32 {
    let mut f: fn(i32, i32) -> i32 = add;
    let a = f(1, 2);
    f = sub;
    a * 10 + f(5, 4)
}

pub fn case_parameter() -> i32 {
    twice(add, 4)
}
