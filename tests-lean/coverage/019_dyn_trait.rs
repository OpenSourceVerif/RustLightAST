// 019. Types / Trait Object / dyn Trait: &dyn Shape, &mut dyn Shape, Box<dyn Shape>

fn apply(f: &dyn Fn(i32) -> i32, x: i32) -> i32 {
    f(x)
}

pub fn case_dyn_fn() -> i32 {
    let k = 3;
    let f = move |x: i32| x * k;
    apply(&f, 5)
}
