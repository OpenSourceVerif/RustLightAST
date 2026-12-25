// 075. Functions & Methods / Function / Diverging Function: fn fail() -> ! { panic!() }

fn fail() -> ! {
    panic!("fail")
}

fn check(x: i32) -> i32 {
    if x > 0 { x } else { fail() }
}

pub fn case_not_called() -> i32 {
    check(3)
}

pub fn case_called() -> i32 {
    check(0)
}
