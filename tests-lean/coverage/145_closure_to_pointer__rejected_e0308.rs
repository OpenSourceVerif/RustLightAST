// 145. Closures / Closure as Value / Coercion to Function Pointer: let f: fn(i32) -> i32 = |x| x + 1; (a closure that captures nothing)
// expect: rejected E0308

pub fn case_captures() -> i32 {
    let k = 1;
    let f: fn(i32) -> i32 = |x| x + k;
    f(5)
}
