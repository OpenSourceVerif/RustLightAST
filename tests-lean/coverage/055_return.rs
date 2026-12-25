// 055. Statements & Control Flow / Jump / Return: return x;, early return, tail expression fn f() -> i32 { 1 }

fn early(x: i32) -> i32 {
    if x < 0 {
        return 0;
    }
    let mut i = 0;
    loop {
        i += 1;
        if i * i > x {
            return i;
        }
    }
}

fn nothing(x: &mut i32) {
    if *x > 0 {
        return;
    }
    *x = 5;
}

pub fn case_early() -> i32 {
    early(-1) * 10 + early(10)
}

pub fn case_without_value() -> i32 {
    let mut a = 1;
    let mut b = 0;
    nothing(&mut a);
    nothing(&mut b);
    a * 10 + b
}
