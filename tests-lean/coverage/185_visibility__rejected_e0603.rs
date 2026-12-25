// 185. Module & Global / Module / Visibility: pub, pub(crate), pub(super), private by default
// expect: rejected E0603

mod a {
    fn hidden() -> i32 {
        2
    }
}

pub fn case_private() -> i32 {
    a::hidden()
}
