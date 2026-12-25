// 144. Closures / Closure as Value / Stored Closure: struct S<F: Fn()> { f: F }, Vec<Box<dyn Fn()>>

struct S {
    f: Box<dyn Fn(i32) -> i32>,
    n: i32,
}

pub fn case_field() -> i32 {
    let k = 2;
    let s = S {
        f: Box::new(move |x: i32| x * k),
        n: 5,
    };
    (s.f)(s.n)
}

pub fn case_tuple() -> i32 {
    let fs = (|x: i32| x + 1, |x: i32| x * 2);
    (fs.0)((fs.1)(5))
}
