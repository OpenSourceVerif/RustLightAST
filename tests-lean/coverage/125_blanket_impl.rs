// 125. Traits / Implementation / Blanket Impl: impl<T: Display> ToString for T

trait Size {
    fn size(x: &Self) -> i32;
}

trait Double {
    fn double(x: &Self) -> i32;
}

impl Size for i32 {
    fn size(x: &i32) -> i32 {
        *x
    }
}

impl Size for bool {
    fn size(_x: &bool) -> i32 {
        1
    }
}

impl<T: Size> Double for T {
    fn double(x: &T) -> i32 {
        2 * <T as Size>::size(x)
    }
}

pub fn case_every_type() -> i32 {
    <i32 as Double>::double(&7) * 10 + <bool as Double>::double(&true)
}
