// 141. Closures / Call Trait / FnOnce: called once, consumes its environment
// part: as a bound

fn once<F: FnOnce() -> Box<i32>>(f: F) -> i32 {
    *f()
}

pub fn case_bound() -> i32 {
    let b = Box::new(5);
    once(|| b)
}
