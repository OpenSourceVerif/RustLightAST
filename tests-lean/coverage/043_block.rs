// 043. Expressions & Operations / Block / Block Expression: { let y = x + 1; y * 2 }

pub fn case_value() -> i32 {
    let x = 3;
    let z = {
        let y = x + 1;
        y * 2
    };
    z + x
}

pub fn case_scope() -> i32 {
    let x = 1;
    {
        let x = 5;
        let _ = x;
    }
    x
}

pub fn case_unit() -> i32 {
    let u = {
        5;
    };
    let () = u;
    2
}
