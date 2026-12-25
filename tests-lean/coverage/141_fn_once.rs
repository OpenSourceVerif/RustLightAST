// 141. Closures / Call Trait / FnOnce: called once, consumes its environment

pub fn case_consumes() -> i32 {
    let b = Box::new(5);
    let f = move || b;
    let c = f();
    *c
}
