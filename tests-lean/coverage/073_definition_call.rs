// 073. Functions & Methods / Function / Definition & Call: fn add(a: i32, b: i32) -> i32 { a + b }, add(1, 2)

fn add(a: i32, b: i32) -> i32 {
    a + b
}

pub fn case_call() -> i32 {
    add(1, add(2, 3))
}

pub fn case_argument_order() -> i32 {
    let mut n = 1;
    add(
        {
            n += 1;
            n
        },
        {
            n *= 10;
            n
        },
    ) * 100
        + n
}
