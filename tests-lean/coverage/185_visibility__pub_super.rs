// 185. Module & Global / Module / Visibility: pub, pub(crate), pub(super), private by default
// part: pub(super)

mod a {
    mod b {
        pub(super) fn f() -> i32 {
            6
        }
    }
    pub fn g() -> i32 {
        b::f()
    }
}

pub fn case_super() -> i32 {
    a::g()
}
