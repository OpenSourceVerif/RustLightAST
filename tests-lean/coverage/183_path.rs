// 183. Module & Global / Module / Path: geometry::area(), crate::a::b, super::f, self::g

fn f() -> i32 {
    1
}

mod a {
    pub fn b() -> i32 {
        super::f() + self::g() + crate::a::c::d()
    }
    fn g() -> i32 {
        10
    }
    pub mod c {
        pub fn d() -> i32 {
            super::super::f() * 100
        }
    }
}

pub fn case_paths() -> i32 {
    a::b() + crate::a::c::d() + self::f()
}
