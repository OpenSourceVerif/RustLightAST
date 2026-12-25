// 030. Expressions & Operations / Operator / Logical: a && b, a || b, !c

pub fn case_values() -> bool {
    let a = true;
    let b = false;
    (a && !b) && (b || a)
}

pub fn case_panic_not_reached() -> bool {
    true || panic!()
}

pub fn case_lazy_and() -> u8 {
    let mut n = 0;
    let _x = false && {
        n += 1;
        true
    };
    n
}

pub fn case_lazy_or() -> u8 {
    let mut n = 0;
    let _x = false || {
        n += 1;
        true
    };
    n
}
