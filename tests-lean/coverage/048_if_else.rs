// 048. Statements & Control Flow / Conditional / If / Else: if c { a } else if d { b } else { e }

fn sign(x: i32) -> i32 {
    if x > 0 {
        1
    } else if x < 0 {
        -1
    } else {
        0
    }
}

pub fn case_chain() -> i32 {
    sign(5) * 100 + sign(-5) * 10 + sign(0)
}

pub fn case_without_else() -> i32 {
    let mut x = 1;
    if x == 1 {
        x = 7;
    }
    if x == 1 {
        x = 8;
    }
    x
}
