// Drops in `Drain`, `IntoIter` and `resize`, also if one of them panics.
use std::cell::Cell;

use std::panic::{catch_unwind, AssertUnwindSafe};

use std::rc::Rc;

struct D(Rc<Cell<u32>>, u32);

impl Drop for D {
    fn drop(&mut self) {
        self.0.set(self.0.get() * 10 + self.1);
        if self.1 == 2 && self.0.get() < 1000 { panic!("two"); }
    }
}

impl Clone for D { fn clone(&self) -> D { self.0.set(self.0.get() + 5); D(self.0.clone(), self.1 + 1) } }

fn three(c: &Rc<Cell<u32>>) -> Vec<D> { vec![D(c.clone(), 1), D(c.clone(), 2), D(c.clone(), 3), D(c.clone(), 4)] }

pub fn case_drain_panics() -> u32 {
    let c = Rc::new(Cell::new(0));
    let mut v = three(&c);
    let r = catch_unwind(AssertUnwindSafe(|| { v.drain(..3); }));
    let n = c.get() * 10 + r.is_err() as u32;
    c.set(1000);
    n * 10 + v.len() as u32 * 5 + v[0].1
}

pub fn case_into_iter_panics() -> u32 {
    let c = Rc::new(Cell::new(0));
    let mut i = three(&c).into_iter();
    std::mem::forget(i.next());
    let r = catch_unwind(AssertUnwindSafe(|| drop(i)));
    c.get() * 10 + r.is_err() as u32
}

pub fn case_resize_clones() -> u32 {
    let c = Rc::new(Cell::new(1000));
    let mut v = Vec::new();
    v.resize(3, D(c.clone(), 1));
    let n = v[0].1 * 100 + v[1].1 * 10 + v[2].1;
    v.resize(1, D(c.clone(), 7));
    let m = c.get();
    c.set(1000);
    m + n
}

pub fn case_resize_same() -> u32 {
    let c = Rc::new(Cell::new(1000));
    let mut v = three(&c);
    v.resize(4, D(c.clone(), 7));
    let n = c.get();
    c.set(1000);
    n
}

pub fn case_drain_nothing_in_it() -> usize {
    let mut v = vec![(), (), (), (), ()];
    v.drain(1..3);
    v.len()
}

pub fn case_drain_both_ends() -> u32 {
    let c = Rc::new(Cell::new(1000));
    let mut v = three(&c);
    {
        let mut d = v.drain(..);
        std::mem::forget(d.next());
        std::mem::forget(d.next_back());
    }
    c.get() + v.len() as u32
}
