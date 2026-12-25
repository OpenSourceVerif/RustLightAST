// 143. Closures / Closure as Value / Returning Closure: fn adder(n: i32) -> impl Fn(i32) -> i32 { move |x| x + n }, Box<dyn Fn(i32) -> i32>
// part: impl Fn

fn adder(n: i32) -> impl Fn(i32) -> i32 {
    move |x| x + n
}

pub fn case_impl() -> i32 {
    adder(3)(4)
}
