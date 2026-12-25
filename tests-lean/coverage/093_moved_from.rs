// 093. Ownership & Drop / Drop / Moved-From Value: a moved-out variable is not dropped (drop flags)

fn take(b: Box<i32>) -> i32 {
    *b
}

fn maybe(c: bool) -> i32 {
    let b = Box::new(4);
    let mut n = 0;
    if c {
        n = take(b);
    }
    n
}

pub fn case_flags() -> i32 {
    maybe(true) * 10 + maybe(false)
}
