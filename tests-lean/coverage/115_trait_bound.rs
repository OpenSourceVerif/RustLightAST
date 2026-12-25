// 115. Generics / Constraint / Trait Bound: fn show<T: Display>(x: T), where T: Clone + Debug

trait Size {
    fn size(x: &Self) -> i32;
}

impl Size for i32 {
    fn size(x: &i32) -> i32 {
        *x
    }
}

impl Size for bool {
    fn size(x: &bool) -> i32 {
        if *x { 1 } else { 0 }
    }
}

fn total<T: Size + Clone, U>(a: T, b: U) -> i32
where
    U: Size,
{
    let c = a.clone();
    <T as Size>::size(&c) * 10 + <U as Size>::size(&b)
}

pub fn case_bounds() -> i32 {
    total(4, true) + total(true, 5)
}
