// L. Attributes that say nothing about what a program does, where Rust allows them
#![allow(dead_code, unused_unsafe)]
#![allow(unused_must_use)]
#![warn(unused_mut, reason = "none")]
#![doc = "attributes"]

#[expect(unused_imports)]
use std::cell::Cell;

#[rustfmt::skip]
#[derive(Clone, Copy)]
#[must_use = "a pair"]
#[doc(hidden)]
struct Pair {
    #[allow(non_snake_case)]
    A: i32,
    #[doc = "the second"]
    pub b: i32,
}

#[non_exhaustive]
struct Tuple(#[allow(unused)] i32, #[warn(dead_code)] pub i32);

#[derive(Clone, Copy, PartialEq)]
#[allow(clippy::enum_variant_names)]
enum Kind {
    #[allow(dead_code)]
    First,
    #[rustfmt::skip]
    #[doc = "with a value"]
    Second(#[allow(unused)] i32),
    #[deprecated]
    Third { #[allow(unused)] x: i32 },
}

#[warn(missing_docs)]
trait Shape {
    #[must_use]
    fn area(&self) -> i32;
    #[inline]
    #[track_caller]
    fn twice(&self) -> i32 {
        self.area() * 2
    }
}

#[automatically_derived]
#[deny(unused_variables)]
impl Shape for Pair {
    #[inline(always)]
    #[cold]
    fn area(&self) -> i32 {
        self.A * self.b
    }
}

mod inner {
    #![allow(unused_variables)]
    #![warn(unused)]
    #[inline(never)]
    #[track_caller]
    #[must_use]
    pub fn f(#[allow(unused_mut)] mut x: i32) -> i32 {
        #![allow(unused_assignments)]
        x += 1;
        x
    }
}

#[cold]
const fn seven() -> i32 {
    7
}

#[deprecated(note = "old")]
static S: i32 = 3;

#[allow(non_upper_case_globals)]
const c: i32 = 4;

pub fn case_items() -> i32 {
    let p = Pair { A: 3, #[allow(unused)] b: 4 };
    p.twice() + inner::f(1) + seven() + c
}

pub fn case_fields() -> i32 {
    let t = Tuple(1, 2);
    let k = [Kind::First, Kind::Second(5), Kind::Second(6)];
    let mut n = t.0 + t.1;
    for k in k {
        n += match k {
            #[allow(unreachable_code)]
            Kind::First => 1,
            #[rustfmt::skip]
            Kind::Second(x) => { x * 10 }
            #[expect(deprecated)]
            Kind::Third { x } => x,
        };
    }
    n
}

pub fn case_statements() -> i32 {
    #[allow(unused_mut)]
    let mut x = 1;
    #[rustfmt::skip]
    let y = [1,2,
             3];
    #[allow(unused_unsafe)]
    unsafe {
        x += y[2];
    }
    #[expect(clippy::needless_range_loop)]
    for i in 0..3 {
        x += y[i];
    }
    #[allow(unused_must_use)]
    seven();
    #[allow(clippy::never_loop)]
    loop {
        #[allow(unused)]
        break;
    }
    #[inline(never)]
    #[allow(unused)]
    fn g(x: i32) -> i32 {
        x + 1
    }
    #[allow(dead_code)]
    struct Unused {
        #[doc(hidden)]
        a: i32,
    }
    #[expect(unused_variables)]
    let q = 5;
    #[allow(clippy::let_and_return)]
    g(x)
}

fn with<#[allow(unused)] T: Copy>(x: T) -> T {
    #[allow(unused)]
    {
        x
    }
}

pub fn case_blocks() -> i32 {
    #[warn(unused_parens)]
    if (with(true)) {
        #[allow(unused)]
        match with(2) {
            _ => return 7,
        }
    }
    0
}
