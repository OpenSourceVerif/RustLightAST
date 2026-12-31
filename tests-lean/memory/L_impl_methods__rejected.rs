// L. `impl B` in the method of a trait

trait Each {
    fn each(&self, f: impl FnMut(i32));
}

struct Pair(i32, i32);

impl Each for Pair {
    fn each<F: FnMut(i32)>(&self, mut f: F) {
        f(self.0);
        f(self.1);
    }
}

// The trait has an `impl` where the method has a type parameter.
// expect: rejected E0643
pub fn case_type_parameter_for_the_impl() -> i32 {
    let mut n = 0;
    Pair(1, 2).each(|x| n += x);
    n
}
