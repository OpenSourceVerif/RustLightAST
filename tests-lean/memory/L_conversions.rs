// L. Functions of the library: boxes of slices as vectors, copies of slices, `take` of a
// `RefCell`, the number of weak pointers, the address of a `NonNull`

use std::cell::{Cell, RefCell};
use std::num::NonZeroUsize;
use std::ptr::NonNull;
use std::rc::{Rc, Weak};

pub fn case_into_vec() -> usize {
    let b: Box<[String]> = Box::new([String::from("a"), String::from("bc")]);
    let p = b.as_ptr();
    let mut v = b.into_vec();
    let same = p == v.as_ptr();
    let capacity = v.capacity();
    v.push(String::from("def"));
    (same as usize) * 1000 + capacity * 100 + v[2].len() * 10 + v.len()
}

pub fn case_into_vec_by_path() -> i32 {
    let b: Box<[i32]> = Box::new([1, 2, 3]);
    let v = <[i32]>::into_vec(b);
    let w = <[_]>::into_vec(Box::new([4, 5]));
    v[2] * 10 + w[1]
}

pub fn case_into_vec_without_elements() -> usize {
    let none: Box<[i32]> = Box::new([]);
    let mut v = none.into_vec();
    v.push(3);
    let units: Box<[()]> = Box::new([(), ()]);
    v.len() * 10 + units.into_vec().len()
}

pub fn case_vec_from() -> i32 {
    let b: Box<[i32]> = vec![1, 2].into_boxed_slice();
    let v = Vec::from(b);
    let a = [3, 4];
    let w = Vec::from(&a[..]);
    let x: Vec<i32> = Vec::from(&a);
    v[1] * 100 + w[1] * 10 + x[0]
}

struct Counted<'a>(&'a Cell<i32>);

impl Clone for Counted<'_> {
    fn clone(&self) -> Self {
        self.0.set(self.0.get() + 1);
        Counted(self.0)
    }
}

pub fn case_to_vec() -> i32 {
    let n = Cell::new(0);
    let v = vec![Counted(&n), Counted(&n), Counted(&n)];
    let w = v[1..].to_vec();
    n.get() * 10 + w.len() as i32
}

pub fn case_ref_cell_take() -> usize {
    let r = RefCell::new(vec![1, 2]);
    let v = r.take();
    v.len() * 10 + r.borrow().len()
}

pub fn case_weak_count() -> usize {
    let r = Rc::new(1);
    let w = Rc::downgrade(&r);
    let u = w.clone();
    let two = w.weak_count() * 10 + w.strong_count();
    drop(u);
    let one = w.weak_count();
    drop(r);
    two * 100 + one * 10 + w.weak_count() + Weak::<i32>::new().weak_count()
}

pub fn case_address() -> usize {
    let mut x = [1u32, 2];
    let p = NonNull::from(&mut x[0]);
    let q = unsafe { p.add(1) };
    q.addr().get() - p.addr().get() + p.addr().get() % 4
}

pub fn case_non_zero() -> usize {
    let a = NonZeroUsize::new(5).unwrap();
    let none = NonZeroUsize::new(0).is_none();
    size_of::<Option<NonZeroUsize>>() * 100 + a.get() * 10 + none as usize
}

trait Kind {
    fn kind(&self) -> i32;
}

impl Kind for (i32, i32) {
    fn kind(&self) -> i32 {
        self.0 + self.1
    }
}

impl Kind for &i32 {
    fn kind(&self) -> i32 {
        7
    }
}

pub fn case_paths_of_types() -> i32 {
    let len = <[i32]>::len;
    let v = <Vec<i32>>::with_capacity(3);
    let null = <*const i32>::is_null(v.as_ptr());
    <(i32, i32)>::kind(&(1, 2)) * 100 + <&i32>::kind(&&1) * 10 + len(&[1, 2]) as i32 + null as i32
}
