// 141. Closures / Call Trait / FnOnce: called once, consumes its environment
// expect: rejected E0382

pub fn case_twice() -> i32 {
    let b = Box::new(5);
    let f = move || b;
    let c = f();
    let d = f();
    *c + *d
}
