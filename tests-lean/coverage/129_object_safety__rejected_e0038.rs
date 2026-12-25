// 129. Traits / Dispatch / Object Safety: no dyn for a trait with generic methods or methods returning Self
// expect: rejected E0038

trait Dup {
    fn dup(&self) -> Self;
}

impl Dup for i32 {
    fn dup(&self) -> i32 {
        *self
    }
}

pub fn case_returns_self() -> i32 {
    let x = 5;
    let _d: &dyn Dup = &x;
    x.dup()
}
