// 112. Generics / Generic Item / Generic Struct & Enum: struct Pair<T> { a: T, b: T }, enum Option<T> { Some(T), None }

struct Pair<T> {
    a: T,
    b: T,
}

enum Maybe<T> {
    Some(T),
    None,
}

fn or<T>(m: Maybe<T>, d: T) -> T {
    match m {
        Maybe::Some(x) => x,
        Maybe::None => d,
    }
}

pub fn case_struct() -> i32 {
    let p = Pair { a: 1, b: 2 };
    let q = Pair { a: true, b: false };
    if q.a { p.a * 10 + p.b } else { 0 }
}

pub fn case_enum() -> i32 {
    or(Maybe::Some(4), 5) * 10 + or(Maybe::None, 6)
}
