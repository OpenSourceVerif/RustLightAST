// 145. Closures / Closure as Value / Coercion to Function Pointer: let f: fn(i32) -> i32 = |x| x + 1; (a closure that captures nothing)

pub fn case_coercion() -> i32 {
    let f: fn(i32) -> i32 = |x| x + 1;
    f(5)
}
