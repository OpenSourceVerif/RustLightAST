// 140. Closures / Call Trait / FnMut: called many times, mutates its environment
// part: as a bound

fn three(mut f: impl FnMut()) {
    f();
    f();
    f();
}

pub fn case_bound() -> i32 {
    let mut n = 0;
    three(|| n += 2);
    n
}

pub fn case_dyn() -> i32 {
    let mut n = 0;
    {
        let f: &mut dyn FnMut() = &mut || n += 1;
        f();
        f();
    }
    n
}
