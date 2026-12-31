// L. A written `impl Iterator`: `next`, `for` and `while let`

use std::cell::Cell;
use std::marker::PhantomData;

struct Up {
    n: u32,
    to: u32,
}

impl Iterator for Up {
    type Item = u32;
    fn next(&mut self) -> Option<u32> {
        if self.n < self.to {
            self.n += 1;
            Some(self.n)
        } else {
            None
        }
    }
}

pub fn case_next() -> u32 {
    let mut u = Up { n: 0, to: 2 };
    let a = u.next().unwrap();
    let b = Up::next(&mut u).unwrap();
    a * 100 + b * 10 + u.next().is_none() as u32
}

pub fn case_for() -> u32 {
    let mut n = 0;
    for x in (Up { n: 0, to: 4 }) {
        n = n * 10 + x;
    }
    let u = Up { n: 6, to: 8 };
    for x in u.into_iter() {
        n = n * 10 + x;
    }
    n
}

pub fn case_for_through_reference() -> u32 {
    fn rest(r: &mut Up) -> u32 {
        let mut n = 0;
        for x in r {
            n = n * 10 + x;
        }
        n
    }
    let mut u = Up { n: 0, to: 5 };
    let mut n = 0;
    for x in &mut u {
        n = n * 10 + x;
        if x == 2 {
            break;
        }
    }
    let r = &mut u;
    for x in &mut *r {
        n = n * 10 + x;
        if x == 3 {
            break;
        }
    }
    n * 100 + rest(r)
}

pub fn case_for_box() -> u32 {
    let mut b = Box::new(Up { n: 0, to: 4 });
    let first = b.next().unwrap();
    let mut n = first;
    for x in b {
        n = n * 10 + x;
    }
    n
}

pub fn case_while_let() -> u32 {
    let mut u = Up { n: 0, to: 3 };
    let mut n = 0;
    while let Some(x) = u.next() {
        n = n * 10 + x;
        if x == 3 {
            u.to = 5;
        }
    }
    n
}

pub fn case_nested_loops() -> u32 {
    let mut n = 0;
    'outer: for x in (Up { n: 0, to: 4 }) {
        for y in (Up { n: 0, to: 4 }) {
            if y > x {
                continue 'outer;
            }
            if x == 4 {
                break 'outer;
            }
            n = n * 10 + y;
        }
    }
    n
}

struct Iter<'a, T> {
    slice: &'a [T],
    at: usize,
}

impl<'a, T> std::iter::Iterator for Iter<'a, T> {
    type Item = &'a T;
    fn next(&mut self) -> Option<Self::Item> {
        let x = self.slice.get(self.at);
        self.at += 1;
        x
    }
}

pub fn case_references() -> u32 {
    let v = vec![Box::new(1), Box::new(2), Box::new(3)];
    let mut i = Iter { slice: &v, at: 0 };
    let a = i.next().unwrap();
    let b = i.next().unwrap();
    drop(i);
    let mut n = 0;
    for x in (Iter { slice: &v, at: 1 }) {
        n += **x;
    }
    **a * 100 + **b * 10 + n
}

struct IterMut<'a, T> {
    at: *mut T,
    end: *mut T,
    marker: PhantomData<&'a mut T>,
}

fn iter_mut<T>(v: &mut [T]) -> IterMut<'_, T> {
    let at = v.as_mut_ptr();
    IterMut { at, end: unsafe { at.add(v.len()) }, marker: PhantomData }
}

impl<'a, T> Iterator for IterMut<'a, T> {
    type Item = &'a mut T;
    fn next(&mut self) -> Option<&'a mut T> {
        if self.at == self.end {
            return None;
        }
        let p = self.at;
        unsafe {
            self.at = p.add(1);
            Some(&mut *p)
        }
    }
}

pub fn case_mutable_references() -> u32 {
    let mut v = [1, 2, 3];
    for x in iter_mut(&mut v) {
        *x *= 2;
    }
    let mut i = iter_mut(&mut v);
    let a = i.next().unwrap();
    let b = i.next().unwrap();
    std::mem::swap(a, b);
    v[0] * 100 + v[1] * 10 + v[2]
}

pub fn case_list() -> u32 {
    struct Node {
        value: u32,
        next: Option<Box<Node>>,
    }
    struct Values<'a>(Option<&'a Node>);
    impl<'a> Iterator for Values<'a> {
        type Item = &'a u32;
        fn next(&mut self) -> Option<&'a u32> {
            let Some(node) = self.0 else { return None };
            self.0 = match node.next {
                Some(ref next) => Some(next),
                None => None,
            };
            Some(&node.value)
        }
    }
    let list = Node { value: 1, next: Some(Box::new(Node { value: 2, next: None })) };
    let mut n = 0;
    for v in Values(Some(&list)) {
        n = n * 10 + *v;
    }
    n
}

static LOG: Log = Log(Cell::new(0));
struct Log(Cell<u32>);
unsafe impl Sync for Log {}

struct D(u32);

impl Drop for D {
    fn drop(&mut self) {
        LOG.0.set(LOG.0.get() * 10 + self.0);
    }
}

struct Drops {
    n: u32,
    _last: D,
}

impl Iterator for Drops {
    type Item = D;
    fn next(&mut self) -> Option<D> {
        self.n += 1;
        if self.n > 3 { None } else { Some(D(self.n)) }
    }
}

pub fn case_drop_order() -> u32 {
    LOG.0.set(0);
    for d in (Drops { n: 0, _last: D(9) }) {
        if d.0 == 2 {
            LOG.0.set(LOG.0.get() * 10 + 5);
        }
    }
    for d in (Drops { n: 0, _last: D(8) }) {
        if d.0 == 2 {
            break;
        }
    }
    LOG.0.get()
}

pub fn case_generic_wrapper() -> u32 {
    struct Repeat<T> {
        value: T,
        left: usize,
    }
    impl<T: Clone> Iterator for Repeat<T> {
        type Item = (usize, T);
        fn next(&mut self) -> Option<Self::Item> {
            if self.left == 0 {
                return None;
            }
            self.left -= 1;
            Some((self.left, self.value.clone()))
        }
    }
    let mut n = 0;
    for (i, ref x) in (Repeat { value: Box::new(3), left: 3 }) {
        n = n * 10 + i as u32 * **x;
    }
    n
}

mod own {
    pub trait Iterator {
        fn next(&mut self) -> u32;
    }
    pub struct S;
    impl Iterator for S {
        fn next(&mut self) -> u32 {
            7
        }
    }
}

pub fn case_other_trait_with_the_name() -> u32 {
    use own::Iterator;
    own::S.next()
}
