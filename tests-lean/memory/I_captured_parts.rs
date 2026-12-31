// A closure captures the parts of a variable that it uses, also through references and patterns.
use std::cell::Cell;

struct D<'a>(&'a Cell<u32>, u32);

impl<'a> Drop for D<'a> { fn drop(&mut self) { self.0.set(self.0.get() * 10 + self.1); } }

struct P<'a> { x: D<'a>, y: D<'a>, z: u32 }

struct W<'a> { c: &'a Cell<u32>, n: u32 }

impl<'a> Drop for W<'a> { fn drop(&mut self) { self.c.set(self.c.get() * 10 + self.n); } }

struct S { x: u32, y: u32 }

pub fn case_drop_type_in_move() -> u32 {
    let c = Cell::new(0);
    {
        let w = W { c: &c, n: 3 };
        let f = move || w.n;
        let _d = D(&c, 5);
        c.set(f());
        drop(f);
        c.set(c.get() * 10 + 1);
    }
    c.get()
}

pub fn case_through_shared() -> u32 {
    fn make<'a>(s: &'a S) -> Box<dyn Fn() -> u32 + 'a> { Box::new(|| s.x * 10 + s.y) }
    let s = S { x: 1, y: 2 };
    let f = make(&s);
    f()
}

pub fn case_through_mut() -> u32 {
    fn make<'a>(s: &'a mut S) -> Box<dyn FnMut() -> u32 + 'a> { Box::new(|| { s.x += 1; s.x }) }
    let mut s = S { x: 1, y: 2 };
    let mut f = make(&mut s);
    f();
    let n = f();
    drop(f);
    n * 100 + s.x * 10 + s.y
}

pub fn case_whole_through_shared() -> u32 {
    fn make<'a>(s: &'a u32) -> Box<dyn Fn() -> u32 + 'a> { Box::new(|| *s + 1) }
    let s = 4;
    make(&s)()
}

pub fn case_disjoint_through_mut() -> u32 {
    let mut s = S { x: 1, y: 2 };
    let r = &mut s;
    let mut f = || r.x += 5;
    r.y += 1;
    f();
    r.x * 10 + r.y
}

pub fn case_disjoint_in_box() -> u32 {
    let mut b = Box::new(S { x: 1, y: 2 });
    let mut f = || b.x += 5;
    f();
    let g = || b.y;
    b.x * 10 + g()
}

pub fn case_let_nothing() -> usize {
    let s = String::from("abc");
    let f = || { let _ = s; };
    f();
    s.len()
}

pub fn case_move_let_nothing() -> u32 {
    let c = Cell::new(0);
    {
        let d = D(&c, 1);
        let f = move || { let _ = d; };
        f();
        drop(f);
        c.set(c.get() * 10 + 7);
    }
    c.get()
}

pub fn case_let_parts() -> u32 {
    let c = Cell::new(0);
    {
        let p = P { x: D(&c, 1), y: D(&c, 2), z: 9 };
        let f = || { let P { x, y: _, z } = p; x.1 + z };
        let n = f();
        c.set(c.get() * 100 + n);
        c.set(c.get() * 10 + p.y.1);
    }
    c.get()
}

pub fn case_let_nested() -> usize {
    let p = ((String::from("a"), String::from("bc")), (String::from("def"), 7usize));
    let f = || { let ((_, b), (c, _)) = p; b.len() * 10 + c.len() };
    let n = f();
    n * 100 + p.0.0.len() * 10 + p.1.1
}

pub fn case_match_one_part() -> usize {
    let p = (Some(String::from("a")), String::from("bc"));
    let f = || match p { (Some(x), _) => x.len(), (None, _) => 0 };
    let n = f();
    n * 10 + p.1.len()
}

pub fn case_match_drop_order() -> u32 {
    let c = Cell::new(0);
    {
        let p = (Some(D(&c, 1)), D(&c, 2));
        let f = || { match p { (Some(_), _) => c.set(5), (None, _) => c.set(6) } c.set(c.get() * 10 + 3); };
        f();
        c.set(c.get() * 10 + 4);
    }
    c.get()
}

pub fn case_parts_copied() -> u32 {
    let mut p = (1u32, 2u32);
    let f = move || { let (a, _) = p; a };
    p.0 = 10;
    p.1 = 20;
    f() + p.0 + p.1
}

pub fn case_parts_by_reference() -> usize {
    let mut p = (String::from("a"), String::from("bc"));
    let f = || { let (a, _) = &p; a.len() };
    let n = f();
    p.1.push('x');
    n * 10 + p.1.len()
}

pub fn case_ref_binding() -> usize {
    let mut p = (String::from("a"), String::from("bc"));
    let r = &mut p.1;
    let f = || { let (ref a, _) = p; a.len() };
    r.push('d');
    let n = f();
    n * 10 + p.1.len()
}

pub fn case_part_moved() -> usize {
    let p = (String::from("a"), String::from("bc"));
    let f = || { let (x, _) = p; x.len() };
    let n = f();
    n * 10 + p.1.len()
}

pub fn case_field_moved() -> usize {
    let p = (String::from("a"), String::from("bc"));
    let f = || { let x = p.0; x.len() };
    let n = f();
    n * 10 + p.1.len()
}

pub fn case_match_part() -> usize {
    let p = (Some(String::from("a")), String::from("bc"));
    let f = || match p.0 { Some(x) => x.len(), None => 0 };
    let n = f();
    n * 10 + p.1.len()
}
