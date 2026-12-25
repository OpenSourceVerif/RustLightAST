// 129. Traits / Dispatch / Object Safety: no dyn for a trait with generic methods or methods returning Self

trait Safe {
    fn id(&self) -> i32;
    fn make() -> Self
    where
        Self: Sized;
}

impl Safe for i32 {
    fn id(&self) -> i32 {
        *self
    }
    fn make() -> i32 {
        5
    }
}

pub fn case_where_sized() -> i32 {
    let x = i32::make();
    let d: &dyn Safe = &x;
    d.id()
}
