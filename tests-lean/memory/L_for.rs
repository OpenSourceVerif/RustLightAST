// L. `for` over arrays, slices and vectors, and the iterators behind it

use std::cell::RefCell;
use std::rc::Rc;

pub fn case_array_ref() -> i32 {
    let a = [1, 2, 3];
    let mut s = 0;
    for x in &a {
        s = s * 10 + *x;
    }
    for x in a.iter() {
        s = s * 10 + x;
    }
    s
}
pub fn case_vec_ref() -> i32 {
    let v = vec![1, 2, 3];
    let mut s = 0;
    for x in &v {
        s = s * 10 + x;
    }
    for x in v.iter() {
        s = s * 10 + *x;
    }
    s + v.len() as i32
}
pub fn case_vec_mut() -> i32 {
    let mut v = vec![1, 2, 3];
    for x in &mut v {
        *x += 1;
    }
    for x in v.iter_mut() {
        *x *= 2;
    }
    v[0] * 100 + v[1] * 10 + v[2]
}
pub fn case_array_mut() -> i32 {
    let mut a = [[1, 2], [3, 4]];
    for row in &mut a {
        for x in row {
            *x += 1;
        }
    }
    for row in a.iter_mut() {
        for x in row.iter_mut() {
            *x += 1;
        }
    }
    a[0][0] * 1000 + a[0][1] * 100 + a[1][0] * 10 + a[1][1]
}
pub fn case_vec_owned() -> i32 {
    let v = vec![Box::new(1), Box::new(2)];
    let mut s = 0;
    for b in v {
        s = s * 10 + *b;
    }
    s
}
pub fn case_array_owned() -> i32 {
    let mut s = 0;
    for (a, b) in [(1, 2), (3, 4)] {
        s = s * 100 + a * 10 + b;
    }
    s
}
struct D(Rc<RefCell<Vec<i32>>>, i32);
impl Drop for D {
    fn drop(&mut self) {
        self.0.borrow_mut().push(self.1);
    }
}
pub fn case_break_drops() -> i32 {
    let log = Rc::new(RefCell::new(Vec::new()));
    let v = vec![
        D(log.clone(), 1),
        D(log.clone(), 2),
        D(log.clone(), 3),
        D(log.clone(), 4),
    ];
    for d in v {
        log.borrow_mut().push(d.1 * 10);
        if d.1 == 2 {
            break;
        }
    }
    let mut s = 0;
    for x in log.borrow().iter() {
        s = s * 10 + x;
    }
    s
}
pub fn case_labels() -> i32 {
    let v = vec![1, 2, 3];
    let mut n = 0;
    'a: for x in &v {
        for y in &v {
            if *y == 2 {
                continue 'a;
            }
            if *x == 3 {
                break 'a;
            }
            n += x * 10 + y;
        }
    }
    n
}
pub fn case_by_hand() -> i32 {
    let v = [5, 6, 7];
    let mut it = v.iter();
    let mut s = *it.next().unwrap();
    while let Some(x) = it.next() {
        s = s * 10 + x;
    }
    s
}
pub fn case_rest() -> i32 {
    let v = vec![5, 6, 7];
    let mut it = v.into_iter();
    let mut s = 0;
    for x in &mut it {
        s += x;
        if x == 6 {
            break;
        }
    }
    for x in it {
        s = s * 100 + x;
    }
    s
}
fn sum(s: &[i32]) -> i32 {
    let mut t = 0;
    for x in s {
        t += x;
    }
    t
}
fn bump(s: &mut Vec<i32>) {
    for x in s {
        *x += 1;
    }
}
fn bump2(s: &mut [i32]) {
    for x in s.iter_mut() {
        *x += 1;
    }
    for x in s {
        *x += 1;
    }
}
pub fn case_functions() -> i32 {
    let mut v = vec![1, 2, 3];
    bump(&mut v);
    bump2(&mut v[1..]);
    sum(&v) * 100 + sum(&v[..2])
}
fn count<T>(v: &[T]) -> usize {
    let mut n = 0;
    for _ in v {
        n += 1;
    }
    n
}
fn all<T: Clone>(v: &[T]) -> Vec<T> {
    let mut w = Vec::new();
    for x in v {
        w.push(x.clone());
    }
    w
}
pub fn case_generic() -> usize {
    count(&[(), ()]) * 10 + all(&[Box::new(1)]).len()
}
pub fn case_temporary() -> i32 {
    let mut s = 0;
    for x in vec![1, 2, 3].iter() {
        s += x;
    }
    for x in &vec![1, 2, 3] {
        s += x;
    }
    s
}
pub fn case_into_iter() -> i32 {
    let v = vec![1, 2];
    let mut s = 0;
    for x in (&v).into_iter() {
        s += x;
    }
    let r = &v;
    for x in r.into_iter() {
        s += x;
    }
    for x in v.into_iter() {
        s += x;
    }
    for x in [1, 2].into_iter() {
        s += x;
    }
    s
}
pub fn case_return() -> i32 {
    fn find(v: &Vec<i32>, y: i32) -> Option<&i32> {
        for x in v {
            if *x == y {
                return Some(x);
            }
        }
        None
    }
    let v = vec![4, 5];
    *find(&v, 5).unwrap()
}
pub fn case_references() -> i32 {
    let a = 1;
    let b = 2;
    let mut s = 0;
    for x in vec![&a, &b] {
        s = s * 10 + *x;
    }
    for x in [&a, &b] {
        s = s * 10 + *x;
    }
    s
}
pub fn case_empty() -> i32 {
    let v: Vec<i32> = Vec::new();
    for x in &v {
        return *x;
    }
    let a: [i32; 0] = [];
    for x in a {
        return x;
    }
    3
}
pub fn case_struct_field() -> i32 {
    let mut p = (vec![1, 2], 5);
    let mut n = 0;
    for x in &mut p.0 {
        *x += p.1;
        n += 1;
    }
    p.0[0] * 10 + p.0[1] + n
}
