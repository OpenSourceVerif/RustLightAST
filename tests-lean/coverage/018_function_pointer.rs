// 018. Types / Function / Function Pointer: fn(i32, i32) -> i32, let f: fn(i32, i32) -> i32 = add;

fn add(a: i32, b: i32) -> i32 {
    a + b
}

fn sub(a: i32, b: i32) -> i32 {
    a - b
}

fn choose(c: bool) -> i32 {
    let f = if c {
        add as fn(i32, i32) -> i32
    } else {
        sub as fn(i32, i32) -> i32
    };
    f(5, 3)
}

pub fn case_choose() -> i32 {
    choose(true) * 10 + choose(false)
}
