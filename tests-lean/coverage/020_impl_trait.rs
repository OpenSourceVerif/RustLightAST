// 020. Types / Trait Object / impl Trait: fn f(x: impl Display), fn g() -> impl Fn(i32) -> i32

fn call(f: impl Fn(i32) -> i32) -> i32 {
    f(4)
}

fn adder(n: i32) -> impl Fn(i32) -> i32 {
    move |x| x + n
}

pub fn case_argument() -> i32 {
    call(|x| x * 2)
}

pub fn case_result() -> i32 {
    adder(3)(4)
}
