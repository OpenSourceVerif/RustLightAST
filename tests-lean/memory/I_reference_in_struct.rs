// A reference that comes out of a struct with a borrow in it, and what may be done as long as it is there and after it.

pub struct W<'a> { m: &'a mut i32, n: i32 }

impl<'a> W<'a> {
    fn get(&mut self) -> &mut i32 { &mut *self.m }
    fn long(self) -> &'a mut i32 { self.m }
}

pub struct R<'a> { r: &'a i32 }

impl<'a> R<'a> {
    fn long(&self) -> &'a i32 { self.r }
}

fn two(a: &mut i32, b: &mut i32) { *a += *b; }

pub fn case_one_after_the_other() -> i32 {
    let mut v = 7;
    let mut w = W { m: &mut v, n: 1 };
    *w.get() += 1;
    *w.get() += 1;
    two(&mut w.n, &mut 5);
    let n = w.n;
    v += n;
    v
}

pub fn case_field_beside() -> i32 {
    let mut v = 7;
    let mut w = W { m: &mut v, n: 1 };
    two(&mut w.n, &mut v);
    v + 1
}

pub fn case_moved_out() -> i32 {
    let mut v = 7;
    let s;
    {
        let w = W { m: &mut v, n: 1 };
        s = w.long();
    }
    *s += 1;
    v
}

pub fn case_copied_out() -> i32 {
    let v = 7;
    let s;
    {
        let r = R { r: &v };
        s = r.long();
    }
    *s + v
}

pub fn case_other_variable() -> i32 {
    let mut v = 7;
    let mut u = 8;
    let mut w = W { m: &mut v, n: 1 };
    two(w.get(), &mut u);
    v
}
