// L. `impl B` as the type of a parameter, bounds of implementations: types

trait Shape {
    fn area(&self) -> i32;
}

fn with_value<T: Copy>(v: T, f: impl Fn(T) -> i32) -> i32 {
    f(v)
}

fn callback(f: impl Fn(i32) -> i32) -> i32 {
    f(1)
}

fn shape(x: impl Shape) -> i32 {
    x.area()
}

// The type of an `impl` cannot be written.
// expect: rejected E0107
pub fn case_type_argument_for_the_impl() -> i32 {
    with_value::<i32, _>(1, |x| x + 1)
}

// expect: rejected E0107
pub fn case_only_an_impl() -> i32 {
    callback::<fn(i32) -> i32>(|x| x + 1)
}

// expect: rejected E0277
pub fn case_not_a_function() -> i32 {
    callback(5)
}

// expect: rejected E0277
pub fn case_without_the_trait() -> i32 {
    shape(true)
}

struct Wrap<T>(T);

struct Plain;

impl<T: Copy> Wrap<T> {
    fn get(&self) -> T {
        self.0
    }
}

// The bounds of the implementation decide whether the type has the method.
// expect: rejected E0599
pub fn case_bound_of_the_implementation() -> i32 {
    let _x = Wrap(Plain).get();
    1
}

// expect: rejected E0277
pub fn case_bound_of_the_function() -> i32 {
    let v = vec![Plain];
    let _w = v[..].to_vec();
    1
}
