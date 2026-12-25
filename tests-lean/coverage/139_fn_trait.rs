// 139. Closures / Call Trait / Fn: called many times, reads its environment

fn twice(f: &dyn Fn(i32) -> i32, x: i32) -> i32 {
    f(f(x))
}

pub fn case_reads() -> i32 {
    let k = Box::new(3);
    let f = |x: i32| x * *k;
    twice(&f, 2) + *k
}
