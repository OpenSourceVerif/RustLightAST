// `map`, `from_fn`, `each_ref` and `each_mut` of arrays.
use std::cell::Cell;

use std::mem;

struct D<'a>(&'a Cell<u32>, u32);

impl<'a> Drop for D<'a> { fn drop(&mut self) { self.0.set(self.0.get() * 10 + self.1); } }

pub fn case_map() -> usize {
    let a = [String::from("a"), String::from("bc")].map(|s| s.len());
    a[0] * 10 + a[1]
}

pub fn case_from_fn() -> usize {
    let a: [Box<usize>; 4] = std::array::from_fn(|i| Box::new(i * i));
    *a[3] * 10 + *a[2]
}

pub fn case_each_mut() -> i32 {
    let mut a = [1, 2, 3];
    let [x, y, z] = a.each_mut();
    mem::swap(x, z);
    *y += *x;
    let r = a.each_ref();
    *r[0] * 100 + *r[1] * 10 + *r[2]
}

pub fn case_map_panics() -> u32 {
    let c = Cell::new(0);
    let a = [D(&c, 1), D(&c, 2), D(&c, 3), D(&c, 4)];
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| a.map(|d| { if d.1 == 3 { panic!("three"); } let e = D(d.0, d.1 + 4); mem::forget(d); e })));
    c.get() * 10 + r.is_err() as u32
}

pub fn case_no_elements() -> usize {
    let a: [u32; 0] = [].map(|x: u32| x);
    a.len()
}

pub fn case_no_bytes() -> usize {
    let a = [(), (), ()];
    let mut n = 0;
    let _b = a.map(|x| { n += 1; x });
    n
}
