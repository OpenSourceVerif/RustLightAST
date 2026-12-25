// 117. Generics / Instantiation / Turbofish: id::<i32>(5), "5".parse::<i32>()

fn id<T>(x: T) -> T {
    x
}

pub fn case_explicit() -> u8 {
    id::<u8>(5) + id::<(u8, bool)>((6, true)).0
}
