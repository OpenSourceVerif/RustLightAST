// 190. Module & Global / Global Item / Type Alias: type Km = i32;, type Result<T> = std::result::Result<T, MyError>;

type Km = i32;
type Pair<T> = (T, T);

struct S {
    x: Km,
}

type Alias = S;

fn far(x: Km) -> Km {
    x + 1
}

pub fn case_plain() -> i32 {
    let s: Alias = S { x: 4 };
    far(s.x)
}

pub fn case_constructor() -> i32 {
    let s = Alias { x: 4 };
    s.x
}

pub fn case_generic() -> i32 {
    let p: Pair<Km> = (1, 2);
    p.0 * 10 + p.1
}
