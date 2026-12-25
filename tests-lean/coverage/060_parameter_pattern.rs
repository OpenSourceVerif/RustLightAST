// 060. Pattern Matching / Construct / Parameter Pattern: fn f((a, b): (i32, i32)), |(a, b)| a + b

fn f((a, b): (i32, i32), _: bool) -> i32 {
    a * 10 + b
}

pub fn case_function() -> i32 {
    f((1, 2), true)
}

pub fn case_closure() -> i32 {
    let g = |(a, b): (i32, i32)| a - b;
    g((9, 2))
}
