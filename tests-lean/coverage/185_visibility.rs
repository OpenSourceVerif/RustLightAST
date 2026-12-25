// 185. Module & Global / Module / Visibility: pub, pub(crate), pub(super), private by default

mod a {
    pub struct P {
        pub x: i32,
        y: i32,
    }
    pub fn make() -> P {
        P { x: 1, y: hidden() }
    }
    fn hidden() -> i32 {
        2
    }
    pub(crate) fn second(p: &P) -> i32 {
        p.y
    }
}

pub fn case_public() -> i32 {
    let p = a::make();
    p.x * 10 + a::second(&p)
}
