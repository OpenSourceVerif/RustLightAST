// L. `impl B` as the type of a parameter: borrows

fn choose<'a, R>(v: &'a [i32], f: impl Fn(&'a i32) -> R) -> R {
    f(&v[0])
}

// expect: rejected E0502
pub fn case_result_borrows() -> i32 {
    let mut v = vec![1, 2];
    let r = choose(&v, |x| x);
    v.push(1);
    *r
}

// expect: rejected E0382
pub fn case_called_twice() -> i32 {
    fn twice(f: impl FnOnce() -> i32) -> i32 {
        f() + f()
    }
    twice(|| 1)
}

// expect: rejected E0596
pub fn case_not_mutable() -> i32 {
    fn not_mutable(f: impl FnMut() -> i32) -> i32 {
        f()
    }
    not_mutable(|| 1)
}

trait Each {
    fn each<'a>(&'a self, f: impl Fn(&'a i32) -> &'a i32) -> &'a i32;
}

struct One(i32);

impl Each for One {
    fn each<'a>(&'a self, f: impl Fn(&'a i32) -> &'a i32) -> &'a i32 {
        f(&self.0)
    }
}

// expect: rejected E0506
pub fn case_method_of_a_trait() -> i32 {
    let mut s = One(4);
    let r = s.each(|x| x);
    s.0 = 5;
    *r
}
