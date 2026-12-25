// L. compound assignment with a reference, assignment to several places

pub fn case_vector() -> i32 {
    let mut s = 0;
    for x in vec![1, 2, 3].iter() {
        s += x;
    }
    s
}
pub fn case_array() -> i32 {
    let mut s = 0;
    for x in [1, 2, 3].iter() {
        s += x;
    }
    s
}
pub fn case_reference() -> i32 {
    let mut s = 0;
    let x = &1;
    s += x;
    s
}
pub fn case_element() -> i32 {
    let mut s = 0;
    let v = vec![1];
    let x = &v[0];
    s += x;
    s
}
pub fn case_swap() -> i32 {
    let mut a = 1;
    let mut b = 2;
    (a, b) = (b, a);
    a * 10 + b
}
pub fn case_parts() -> i32 {
    let mut a = [1, 2];
    let mut p = (3, (4, 5));
    let b;
    (a[0], p.1, b) = (7, (8, 9), 1);
    a[0] * 1000 + p.1.0 * 100 + p.1.1 * 10 + b + p.0
}
struct D<'a>(&'a std::cell::Cell<i32>, i32);
impl<'a> Drop for D<'a> {
    fn drop(&mut self) {
        self.0.set(self.0.get() * 10 + self.1);
    }
}
pub fn case_drops() -> i32 {
    let c = std::cell::Cell::new(0);
    {
        let mut a = D(&c, 1);
        let mut b = D(&c, 2);
        (b, a) = (D(&c, 3), D(&c, 4));
        c.set(c.get() * 10);
        let _ = (&a, &b);
    }
    c.get()
}
pub fn case_compound() -> i32 {
    let mut v = vec![1, 2];
    for (x, y) in [(1, 2), (3, 4)].iter() {
        v[0] += x;
        v[1] -= y;
        v[1] <<= x;
    }
    v[0] * 100 + v[1]
}
pub fn case_shift() -> i32 {
    let mut a = 1;
    let b = 3u8;
    a <<= &b;
    a -= &2;
    a
}
