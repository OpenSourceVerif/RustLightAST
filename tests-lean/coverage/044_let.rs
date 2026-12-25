// 044. Statements & Control Flow / Statement / Let: let x = 1;, let mut x: i32 = 0;, let x; (initialized later)

pub fn case_annotated() -> i32 {
    let mut x: i32 = 0;
    x += 2;
    x
}

pub fn case_inferred_later() -> u8 {
    let x = 5;
    let y: u8 = x;
    y
}

pub fn case_initialized_later() -> i32 {
    let x: i32;
    let c = true;
    if c {
        x = 1;
    } else {
        x = 2;
    }
    x
}
