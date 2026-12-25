// 054. Statements & Control Flow / Jump / Break & Continue: break, continue, break 'outer, continue 'outer

pub fn case_plain() -> i32 {
    let mut i = 0;
    let mut s = 0;
    loop {
        i += 1;
        if i == 3 {
            continue;
        }
        if i == 6 {
            break;
        }
        s = s * 10 + i;
    }
    s
}
