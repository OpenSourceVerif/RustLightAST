// 151. Error Handling / Recoverable Error / Option: Some(v), None, opt.unwrap_or(0)

enum Opt<T> {
    Some(T),
    None,
}

fn unwrap_or<T>(o: Opt<T>, d: T) -> T {
    match o {
        Opt::Some(x) => x,
        Opt::None => d,
    }
}

pub fn case_defined_here() -> i32 {
    unwrap_or(Opt::Some(4), 0) * 10 + unwrap_or(Opt::None, 7)
}
