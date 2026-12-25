// 142. Closures / Closure as Value / Closure Parameter: fn apply<F: Fn(i32) -> i32>(f: F, x: i32) -> i32, fn run(f: &dyn Fn())
// part: generic

fn apply<F: Fn(i32) -> i32>(f: F, x: i32) -> i32 {
    f(x)
}

pub fn case_generic() -> i32 {
    let k = 4;
    apply(|x| x + k, 5)
}
