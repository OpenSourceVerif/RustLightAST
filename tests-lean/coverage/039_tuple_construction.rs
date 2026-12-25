// 039. Expressions & Operations / Construction / Tuple: (1, true), ()

pub fn case_order() -> i32 {
    let mut n = 1;
    let t = (
        {
            n += 1;
            n
        },
        {
            n *= 5;
            n
        },
        true,
    );
    if t.2 { t.0 * 100 + t.1 } else { 0 }
}

pub fn case_empty() {
    ()
}
