// `&'s mut W<'a>` exists only if `'a` outlives `'s`: what comes out of a struct by a reference keeps the borrow in it.

pub struct W<'a> { m: &'a mut i32, n: i32 }

impl<'a> W<'a> {
    fn get(&mut self) -> &mut i32 { &mut *self.m }
    fn look(&self) -> &i32 { &*self.m }
    fn own(&mut self) -> &mut i32 { &mut self.n }
}

fn open<'s, 'a>(w: &'s mut W<'a>) -> &'s mut i32 { &mut *w.m }
fn two(_a: &mut i32, _b: &mut i32) {}

// expect: rejected E0506
pub fn case_assign() -> i32 {
    let mut v = 7;
    let mut w = W { m: &mut v, n: 1 };
    let s = w.get();
    v = 3;
    *s = 1;
    v
}

// expect: rejected E0499
pub fn case_argument() -> i32 {
    let mut v = 7;
    let mut w = W { m: &mut v, n: 1 };
    two(w.get(), &mut v);
    v
}

// expect: rejected E0499
pub fn case_swap() -> i32 {
    let mut v = 7;
    let mut w = W { m: &mut v, n: 1 };
    std::mem::swap(w.get(), &mut v);
    v
}

// expect: rejected E0499
pub fn case_function() -> i32 {
    let mut v = 7;
    let mut w = W { m: &mut v, n: 1 };
    let s = open(&mut w);
    two(s, &mut v);
    v
}

// The signature does not tell that `v` is not touched.
// expect: rejected E0499
pub fn case_own_field() -> i32 {
    let mut v = 7;
    let mut w = W { m: &mut v, n: 1 };
    two(w.own(), &mut v);
    v
}

// expect: rejected E0506
pub fn case_shared() -> i32 {
    let mut v = 7;
    let w = W { m: &mut v, n: 1 };
    let s = w.look();
    v = 3;
    *s + v
}
