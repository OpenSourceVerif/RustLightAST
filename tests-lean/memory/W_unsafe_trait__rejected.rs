// `unsafe` belongs to the trait and to its implementations alike.

trait Safe {
    fn one(&self) -> i32 {
        1
    }
}

unsafe trait Danger {
    fn two(&self) -> i32 {
        2
    }
}

struct A;
struct B;
struct C(*const u8);
struct D<T>(T);
struct E;

unsafe impl Safe for A {}

// expect: rejected E0199
pub fn case_unsafe_impl() -> i32 {
    A.one()
}

impl Danger for B {}

// expect: rejected E0200
pub fn case_safe_impl() -> i32 {
    B.two()
}

impl Send for C {}

// expect: rejected E0200
pub fn case_send() -> bool {
    let c = C(std::ptr::null());
    c.0.is_null()
}

impl<T> Sync for D<T> {}

// expect: rejected E0200
pub fn case_sync() -> i32 {
    D(1).0
}

unsafe impl Drop for E {
    fn drop(&mut self) {}
}

// expect: rejected E0199
pub fn case_drop() -> i32 {
    let _e = E;
    1
}

impl Danger for i32 {}

fn bound<T: Danger>(x: T) -> i32 {
    x.two()
}

// expect: rejected E0200
pub fn case_through_bound() -> i32 {
    bound(5)
}
