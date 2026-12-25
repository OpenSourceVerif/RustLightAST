// 111. Generics / Generic Item / Generic Function: fn id<T>(x: T) -> T

fn id<T>(x: T) -> T {
    x
}

fn first<A, B>(a: A, _b: B) -> A {
    a
}

pub fn case_types() -> i32 {
    let b = id(Box::new(4));
    if id(true) { id(3) * 10 + *b } else { 0 }
}

pub fn case_two_parameters() -> i32 {
    first(6, false) + first(1, 2u8)
}
