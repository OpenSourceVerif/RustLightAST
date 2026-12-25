// 123. Traits / Definition / Generic Trait: trait From<T> { fn from(t: T) -> Self; }

trait Make<T> {
    fn make(t: T) -> Self;
}

impl Make<bool> for i32 {
    fn make(t: bool) -> i32 {
        if t { 10 } else { 20 }
    }
}

impl Make<u8> for i32 {
    fn make(t: u8) -> i32 {
        t as i32
    }
}

pub fn case_two_impls() -> i32 {
    let a: i32 = Make::make(true);
    a + <i32 as Make<u8>>::make(3)
}
