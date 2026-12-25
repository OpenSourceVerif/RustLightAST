// 045. Statements & Control Flow / Statement / Expression Statement: f(x);, x += 1;

fn f(x: &mut i32) -> i32 {
    *x += 1;
    *x
}

pub fn case_discarded() -> i32 {
    let mut x = 0;
    f(&mut x);
    x += 1;
    f(&mut x);
    x
}

pub fn case_if_statement() -> i32 {
    let mut x = 0;
    if x == 0 {
        x = 5;
    }
    match x {
        5 => {
            x += 1;
        }
        _ => {}
    }
    x
}
