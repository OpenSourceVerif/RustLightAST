// 109. Borrowing & Lifetime / Lifetime / Lifetime Bound: T: 'a, 'a: 'b, where T: 'static

fn shorter<'a, 'b>(x: &'a i32, _y: &'b i32) -> &'b i32
where
    'a: 'b,
{
    x
}

fn keep<'a, T: 'a>(x: &'a T) -> &'a T {
    x
}

fn own<T>(x: T) -> T
where
    T: 'static,
{
    x
}

pub fn case_bounds() -> i32 {
    let x = 3;
    let y = 4;
    *shorter(&x, &y) * 100 + *keep(&y) * 10 + own(5)
}
