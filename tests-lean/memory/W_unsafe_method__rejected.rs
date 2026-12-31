// A method is `unsafe` in the trait and in its implementations alike.

trait Safe {
    fn one(&self) -> i32 {
        1
    }
    unsafe fn raw(&self) -> i32 {
        2
    }
}

struct F;
struct G;

impl Safe for F {
    fn raw(&self) -> i32 {
        3
    }
}

// expect: rejected E0053
pub fn case_method_is_safe() -> i32 {
    unsafe { F.raw() }
}

impl Safe for G {
    unsafe fn one(&self) -> i32 {
        3
    }
}

// expect: rejected E0053
pub fn case_method_is_unsafe() -> i32 {
    G.one()
}
