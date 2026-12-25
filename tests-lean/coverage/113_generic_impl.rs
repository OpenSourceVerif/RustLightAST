// 113. Generics / Generic Item / Generic Impl: impl<T> Pair<T> { fn swap(self) -> Self { .. } }

struct Pair<T> {
    a: T,
    b: T,
}

impl<T> Pair<T> {
    fn swap(self) -> Self {
        Pair {
            a: self.b,
            b: self.a,
        }
    }
}

pub fn case_swap() -> i32 {
    let p = Pair { a: 1, b: 2 }.swap();
    p.a * 10 + p.b
}
