// 186. Module & Global / Crate / Crate & Dependency: extern crate foo;, [dependencies] in Cargo.toml, std / core / alloc
// with: crate support/186_foo.rs

extern crate alloc;
extern crate foo;

pub fn case_dependency() -> i32 {
    foo::answer() + *alloc::boxed::Box::new(1) + core::cmp::max(2, 3)
}
