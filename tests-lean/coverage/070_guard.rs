// 070. Pattern Matching / Match Feature / Guard: Some(x) if x > 0 => ..

fn f(x: i32) -> i32 {
    match x {
        n if n > 10 => 1,
        n if n % 2 == 0 => n,
        _ => -1,
    }
}

pub fn case_guards() -> i32 {
    f(11) * 100 + f(4) * 10 + f(5)
}

pub fn case_every_alternative() -> u8 {
    match (1u8, 2u8) {
        (x, _) | (_, x) if x == 2 => x,
        _ => 0,
    }
}

pub fn case_guard_does_not_move() -> i32 {
    let b = Box::new(5);
    match b {
        c if *c > 9 => *c,
        c => *c + 1,
    }
}
