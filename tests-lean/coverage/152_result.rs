// 152. Error Handling / Recoverable Error / Result: Ok(v), Err(e), "5".parse::<i32>()

enum Res<T, E> {
    Good(T),
    Bad(E),
}

fn part(a: i32, b: i32) -> Res<i32, u8> {
    if b == 0 {
        Res::Bad(1)
    } else {
        Res::Good(a / b)
    }
}

fn number(r: Res<i32, u8>) -> i32 {
    match r {
        Res::Good(x) => x,
        Res::Bad(e) => -(e as i32),
    }
}

pub fn case_defined_here() -> i32 {
    number(part(8, 2)) * 10 + number(part(1, 0))
}
