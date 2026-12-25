// 144. Closures / Closure as Value / Stored Closure: struct S<F: Fn()> { f: F }, Vec<Box<dyn Fn()>>
// part: generic field and Vec

struct S<F: Fn() -> i32> {
    f: F,
}

pub fn case_generic() -> i32 {
    let s = S { f: || 4 };
    (s.f)()
}

pub fn case_vec() -> i32 {
    let v: Vec<Box<dyn Fn() -> i32>> = vec![Box::new(|| 1), Box::new(|| 2)];
    v[0]() * 10 + v[1]()
}
