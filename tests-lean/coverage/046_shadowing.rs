// 046. Statements & Control Flow / Statement / Shadowing: let x = 1; let x = x + 1;

pub fn case_same_scope() -> i32 {
    let x = 1;
    let x = x + 1;
    let x = x * 10;
    x
}

pub fn case_other_type() -> bool {
    let x = 1;
    let x = x == 1;
    x
}

pub fn case_old_value_lives() -> i32 {
    let x = 1;
    let r = &x;
    let x = 5;
    *r * 10 + x
}
