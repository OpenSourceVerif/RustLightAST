// 054. Statements & Control Flow / Jump / Break & Continue: break, continue, break 'outer, continue 'outer
// part: as an expression

pub fn case_in_match() -> i32 {
    let mut i = 0;
    loop {
        match i {
            4 => break,
            _ => i += 1,
        }
    }
    i
}
