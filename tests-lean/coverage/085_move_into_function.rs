// 085. Ownership & Drop / Move / Move into Function: take(s);

fn take(b: Box<i32>) -> i32 {
    *b
}

fn through(b: Box<i32>) -> Box<i32> {
    b
}

pub fn case_take() -> i32 {
    let b = Box::new(4);
    take(b)
}

pub fn case_and_back() -> i32 {
    let b = Box::new(4);
    let c = through(through(b));
    *c
}
