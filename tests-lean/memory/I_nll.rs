// I. a borrow ends with the last use of the reference

pub fn case_write_after_last_use() -> i32 {
    let mut x: i32 = 5;
    let r: &mut i32 = &mut x;
    *r += 1;
    x += 10;
    x
}

pub fn case_in_one_branch() -> i32 {
    let mut x: i32 = 5;
    let r: &mut i32 = &mut x;
    if *r > 3 {
        *r = 1;
    } else {
        x = 2;
    }
    x
}

// r no longer refers to x when x is written.
pub fn case_reference_assigned_again() -> i32 {
    let mut x: i32 = 5;
    let y: i32 = 6;
    let mut r: &i32 = &x;
    let a: i32 = *r;
    r = &y;
    x = 7;
    a * 100 + *r * 10 + x
}

pub fn case_move_after_last_use() -> i32 {
    let a: Box<i32> = Box::new(5);
    let r: &i32 = &*a;
    let x: i32 = *r;
    let b: Box<i32> = a;
    x * 10 + *b
}
