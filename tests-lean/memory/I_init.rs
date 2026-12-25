// I. variables that get their value later

pub fn case_in_both_branches() -> i32 {
    let c: bool = true;
    let x: i32;
    if c {
        x = 1;
    } else {
        x = 2;
    }
    x
}

pub fn case_before_the_loop_ends() -> i32 {
    let x: i32;
    let mut i: i32 = 0;
    loop {
        i += 3;
        if i > 10 {
            x = i;
            break;
        }
    }
    x
}
