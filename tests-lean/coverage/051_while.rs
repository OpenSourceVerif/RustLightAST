// 051. Statements & Control Flow / Loop / While: while i < n { i += 1; }

pub fn case_sum() -> i32 {
    let mut i = 0;
    let mut s = 0;
    while i < 10 {
        i += 1;
        s += i;
    }
    s
}

pub fn case_never() -> i32 {
    while false {
        panic!();
    }
    3
}

pub fn case_continue() -> i32 {
    let mut i = 0;
    let mut s = 0;
    while i < 6 {
        i += 1;
        if i % 2 == 0 {
            continue;
        }
        s = s * 10 + i;
    }
    s
}
