// 185. Module & Global / Module / Visibility: pub, pub(crate), pub(super), private by default
// expect: rejected E0616

mod a {
    pub struct P {
        y: i32,
    }
    pub fn make() -> P {
        P { y: 1 }
    }
}

pub fn case_private_field() -> i32 {
    a::make().y
}
