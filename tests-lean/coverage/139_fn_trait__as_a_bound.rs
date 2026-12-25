// 139. Closures / Call Trait / Fn: called many times, reads its environment
// part: as a bound

fn twice<F: Fn(i32) -> i32>(f: F, x: i32) -> i32 {
    f(f(x))
}

pub fn case_bound() -> i32 {
    let k = 3;
    twice(|x| x * k, 2)
}
