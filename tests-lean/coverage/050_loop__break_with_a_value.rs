// 050. Statements & Control Flow / Loop / Loop: loop { .. }, let v = loop { break 5; };
// part: break with a value

pub fn case_value() -> i32 {
    let mut i = 0;
    let v = loop {
        i += 1;
        if i == 4 {
            break i * 5;
        }
    };
    v
}
