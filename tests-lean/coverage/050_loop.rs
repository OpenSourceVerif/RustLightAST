// 050. Statements & Control Flow / Loop / Loop: loop { .. }, let v = loop { break 5; };

pub fn case_break() -> i32 {
    let mut i = 0;
    loop {
        i += 1;
        if i == 5 {
            break;
        }
    }
    i
}

pub fn case_nested() -> i32 {
    let mut n = 0;
    let mut i = 0;
    loop {
        i += 1;
        if i > 3 {
            break;
        }
        let mut j = 0;
        loop {
            j += 1;
            if j > i {
                break;
            }
            n += 1;
        }
    }
    n
}
