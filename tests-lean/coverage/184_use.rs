// 184. Module & Global / Module / Use Declaration: use std::collections::HashMap;, use a::{b, c};, pub use x::y;

mod a {
    pub fn b() -> i32 {
        1
    }
    pub fn c() -> i32 {
        2
    }
    pub mod x {
        pub fn y() -> i32 {
            3
        }
    }
    pub use self::x::y;
}

use a::{b, c as see};

mod all {
    pub fn p() -> i32 {
        4
    }
    pub fn q() -> i32 {
        5
    }
}

use all::*;

pub fn case_use() -> i32 {
    b() * 1000 + see() * 100 + p() * 10 + q()
}

pub fn case_re_export() -> i32 {
    a::y()
}
