// 137. Closures / Capture / By Value: let f = move || x + 1;, let f = || drop(s);

fn take(b: Box<i32>) -> i32 {
    *b
}

pub fn case_move() -> i32 {
    let mut x = 4;
    let f = move || x + 1;
    x = 10;
    f() * 100 + x
}

pub fn case_moved_by_use() -> i32 {
    let b = Box::new(6);
    let f = || take(b);
    f()
}
