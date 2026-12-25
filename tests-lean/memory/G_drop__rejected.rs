// G. what is not allowed with drops

struct D(i32);

impl Drop for D {
    fn drop(&mut self) {
        self.0 = 0;
    }
}

struct Named {
    b: Box<i32>,
}

impl Drop for Named {
    fn drop(&mut self) {
        *self.b = 0;
    }
}

struct Guard<'a>(&'a mut i32);

impl<'a> Drop for Guard<'a> {
    fn drop(&mut self) {
        *self.0 += 1;
    }
}

// expect: rejected E0382
pub fn case_used_after_drop() -> i32 {
    let a: D = D(1);
    drop(a);
    a.0
}

// The drop at the end needs all fields.
// expect: rejected E0509
pub fn case_field_moved_out() -> i32 {
    let a: Named = Named { b: Box::new(1) };
    let b: Box<i32> = a.b;
    *b
}

// The drop of _g at the end is a use of the reference.
// expect: rejected E0503
pub fn case_read_before_the_guard_is_dropped() -> i32 {
    let mut n: i32 = 1;
    let _g: Guard = Guard(&mut n);
    n + 1
}

// g is dropped after n, because it was declared first.
// expect: rejected E0597
pub fn case_guard_lives_longer() -> i32 {
    let mut m: i32 = 1;
    let mut g: Guard = Guard(&mut m);
    let mut n: i32 = 1;
    g = Guard(&mut n);
    *g.0
}

// expect: rejected E0040
pub fn case_method() -> i32 {
    let mut a: D = D(1);
    a.drop();
    1
}
