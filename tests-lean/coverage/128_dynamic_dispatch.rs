// 128. Traits / Dispatch / Dynamic Dispatch: let s: &dyn Shape = &sq; s.area(); (through a vtable)

fn call(f: &dyn Fn(i32) -> i32) -> i32 {
    f(10)
}

pub fn case_dyn_fn() -> i32 {
    let k = 2;
    let f = move |x: i32| x + k;
    let g = |x: i32| x * 3;
    call(&f) * 100 + call(&g)
}
