// 054. Statements & Control Flow / Jump / Break & Continue: break, continue, break 'outer, continue 'outer
// part: labels

pub fn case_continue_outer() -> i32 {
    let mut s = 0;
    let mut i = 0;
    'outer: while i < 3 {
        i += 1;
        loop {
            s += i;
            continue 'outer;
        }
    }
    s
}
