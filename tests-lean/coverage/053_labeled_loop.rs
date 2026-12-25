// 053. Statements & Control Flow / Loop / Labeled Loop: 'outer: loop { loop { break 'outer; } }

pub fn case_break_outer() -> i32 {
    let mut n = 0;
    'outer: loop {
        loop {
            n += 1;
            if n == 3 {
                break 'outer;
            }
        }
    }
    n
}

pub fn case_labeled_block() -> i32 {
    let c = true;
    'a: {
        if c {
            break 'a 4;
        }
        5
    }
}
