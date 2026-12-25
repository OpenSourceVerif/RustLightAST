// 116. Generics / Instantiation / Type Inference: let v = id(5); (T = i32)

fn id<T>(x: T) -> T {
    x
}

fn same<T>(x: T, _y: T) -> T {
    x
}

pub fn case_default() -> i32 {
    let v = id(5);
    v
}

pub fn case_from_later_use() -> u8 {
    let v = id(5);
    let w: u8 = same(v, 1);
    w
}

pub fn case_closure() -> u16 {
    let f = |x| x + 1;
    f(5u16)
}
