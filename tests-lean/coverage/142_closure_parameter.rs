// 142. Closures / Closure as Value / Closure Parameter: fn apply<F: Fn(i32) -> i32>(f: F, x: i32) -> i32, fn run(f: &dyn Fn())

fn run(f: &dyn Fn(i32) -> i32, g: Box<dyn Fn(i32) -> i32>) -> i32 {
    g(f(1))
}

pub fn case_dyn() -> i32 {
    let k = 4;
    run(&|x: i32| x + k, Box::new(|x: i32| x * 10))
}
