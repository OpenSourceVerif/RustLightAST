// 140. Closures / Call Trait / FnMut: called many times, mutates its environment

pub fn case_state() -> i32 {
    let mut n = 0;
    let mut next = move || {
        n += 1;
        n
    };
    next();
    next();
    next() * 10 + n
}
