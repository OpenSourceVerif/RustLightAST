// 136. Closures / Capture / By Mutable Reference: let mut f = || count += 1;

pub fn case_count() -> i32 {
    let mut count = 0;
    {
        let mut f = || count += 1;
        f();
        f();
    }
    count
}

pub fn case_result() -> i32 {
    let mut n = 1;
    let mut f = |k: i32| {
        n *= k;
        n
    };
    let a = f(3);
    let b = f(5);
    a * 100 + b + n
}
