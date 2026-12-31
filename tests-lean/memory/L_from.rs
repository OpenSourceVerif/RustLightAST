// L. `T::from(x)` and `x.into()` for the types of the library

use std::cell::{Cell, RefCell};
use std::ptr::NonNull;
use std::rc::{Rc, Weak};

pub fn case_rc_of_a_vector() -> i32 {
    let v = vec![1, 2, 3];
    let r: Rc<[i32]> = Rc::from(v);
    let s: Rc<[i32]> = vec![4, 5].into();
    r[0] + r[2] * 10 + s[1] * 100
}

pub fn case_rc_of_a_slice() -> i32 {
    let mut a = [1, 2, 3];
    let r: Rc<[i32]> = Rc::from(&a[1..]);
    let s: Rc<[i32]> = (&mut a[..2]).into();
    a[0] = 7;
    r[0] + r[1] * 10 + s[0] * 100
}

pub fn case_rc_of_an_array() -> i32 {
    let r: Rc<[i32]> = Rc::from([1, 2, 3]);
    let s: Rc<[i32]> = [4, 5].into();
    r[2] * 10 + s[0]
}

pub fn case_rc_of_a_string() -> usize {
    let r: Rc<str> = Rc::from("hello");
    let s: Rc<str> = "ab".into();
    let t: Rc<str> = Rc::from(String::from("xyz"));
    r.len() * 100 + s.len() * 10 + t.len()
}

pub fn case_rc_of_a_box() -> i32 {
    let r: Rc<i32> = Rc::from(Box::new(4));
    let b: Box<[i32]> = Box::new([1, 2]);
    let s: Rc<[i32]> = b.into();
    *r + s[1] * 10
}

pub fn case_rc_of_a_value() -> i32 {
    let r: Rc<i32> = Rc::from(4);
    let s: Rc<i32> = 5.into();
    let t = Rc::from(7u8);
    let v: Rc<Vec<i32>> = Rc::from(vec![1]);
    *r + *s * 10 + *t as i32 * 100 + v.len() as i32
}

pub fn case_arguments_of_the_path() -> i32 {
    let r = Rc::<[i32]>::from(vec![1]);
    let s = <Rc<[i32]>>::from(vec![2]);
    r[0] * 10 + s[0]
}

struct Loud<'a>(&'a Cell<i32>, i32);

impl<'a> Clone for Loud<'a> {
    fn clone(&self) -> Self {
        self.0.set(self.0.get() * 10 + 9);
        Loud(self.0, self.1 + 1)
    }
}

impl<'a> Drop for Loud<'a> {
    fn drop(&mut self) {
        self.0.set(self.0.get() * 10 + self.1);
    }
}

pub fn case_values_are_moved() -> i32 {
    let log = Cell::new(0);
    {
        let r: Rc<[Loud]> = vec![Loud(&log, 1), Loud(&log, 2)].into();
        let s = r.clone();
        drop(r);
        log.set(log.get() * 10 + 7);
        let b: Rc<Loud> = Rc::from(Box::new(Loud(&log, 3)));
        assert_eq!(s.len(), 2);
    }
    log.get()
}

pub fn case_values_are_cloned() -> i32 {
    let log = Cell::new(0);
    {
        let a = [Loud(&log, 1), Loud(&log, 4)];
        let r: Rc<[Loud]> = Rc::from(&a[..]);
        log.set(log.get() * 10 + r[1].1);
    }
    log.get()
}

pub fn case_without_bytes() -> usize {
    let r: Rc<[()]> = Rc::from(vec![(), ()]);
    let s: Rc<[i32]> = Rc::from(Vec::new());
    let t: Rc<str> = Rc::from("");
    let u: Rc<[i32]> = Rc::from(&[][..]);
    let b: Rc<()> = Rc::from(Box::new(()));
    r.len() * 1000 + s.len() + t.len() + u.len() + Rc::strong_count(&s) + Rc::strong_count(&b)
}

pub fn case_weak() -> usize {
    let r: Rc<[u8]> = Rc::from(vec![1, 2]);
    let w: Weak<[u8]> = Rc::downgrade(&r);
    let n = w.upgrade().map(|r| r.len()).unwrap();
    drop(r);
    n * 10 + w.upgrade().is_none() as usize
}

pub fn case_raw_string() -> usize {
    let r: Rc<str> = Rc::from("abc");
    let p = Rc::into_raw(r);
    unsafe {
        let n = (&*p).len();
        Rc::increment_strong_count(p);
        let r = Rc::from_raw(p);
        let k = Rc::strong_count(&r);
        Rc::decrement_strong_count(p);
        n * 10 + k
    }
}

pub fn case_boxes() -> i32 {
    let a: Box<[i32]> = Box::from(vec![1, 2]);
    let b: Box<[i32]> = vec![3, 4].into();
    let c: Box<i32> = Box::from(3);
    let d: Box<str> = "abc".into();
    let e = [1, 2, 3];
    let f: Box<[i32]> = Box::from(&e[..2]);
    let g: Box<[i32]> = e.into();
    let h: Box<str> = String::from("abcd").into();
    a[1] + b[0] * 10 + *c * 100 + d.len() as i32 * 1000 + (f.len() + g.len() + h.len()) as i32 * 10000
}

pub fn case_vectors() -> usize {
    let a: Vec<i32> = [1, 2].into();
    let b: Vec<i32> = (&a[..1]).into();
    let c: Vec<u8> = "abc".into();
    let d: Vec<u8> = String::from("ab").into();
    let e: Vec<u8> = Vec::from("x");
    a.len() * 10000 + b.len() * 1000 + c.len() * 100 + d.len() * 10 + e.len()
}

pub fn case_strings() -> usize {
    let s: String = "abc".into();
    let t = String::from('x');
    let u: String = '\u{e9}'.into();
    let b: Box<str> = "four".into();
    let v = String::from(b);
    let w: String = (&v).into();
    let mut b: Box<str> = "ab".into();
    assert_eq!(b.len(), 2);
    b = b.into_string().into();
    assert_eq!(b.into_boxed_bytes()[1], 98);
    s.len() * 10000 + t.len() * 1000 + u.len() * 100 + v.len() * 10 + w.len()
}

pub fn case_numbers() -> i64 {
    let a: i64 = 3i32.into();
    let b = i64::from(7u32);
    let c = u64::from(true);
    let d = u32::from('a');
    let e = char::from(98u8);
    let f: usize = 3u8.into();
    let g: i128 = u64::MAX.into();
    a + b * 10 + c as i64 * 100 + d as i64 * 1000 + e as i64 + f as i64 + (g >> 64) as i64
}

pub fn case_other_types() -> i32 {
    let a: Option<i32> = 3.into();
    let b = Option::from(4);
    let c: Option<i32> = b;
    let d: Cell<i32> = 5.into();
    let e = RefCell::from(6);
    let mut x = 7;
    let p: NonNull<i32> = (&mut x).into();
    a.unwrap() + c.unwrap() * 10 + d.get() * 100 + *e.borrow() * 1000 + unsafe { *p.as_ptr() } * 10000
}

pub fn case_the_same_type() -> i32 {
    let a: i32 = 3i32.into();
    let s: String = String::from("ab").into();
    let t = String::from(s);
    let r: Rc<i32> = Rc::new(4).into();
    a + t.len() as i32 * 10 + *r * 100
}

fn length(r: Rc<str>) -> usize {
    r.len()
}

fn content(x: Option<Box<i32>>) -> i32 {
    *x.unwrap()
}

pub fn case_arguments() -> i32 {
    length("abc".into()) as i32 + content(Some(4.into())) * 10
}

struct Meters(i32);

impl Meters {
    fn from(n: i32) -> Meters {
        Meters(n)
    }
    fn into(self) -> i32 {
        self.0 + 1
    }
}

pub fn case_functions_of_the_type() -> i32 {
    Meters::from(3).into()
}

pub fn case_as_a_value() -> usize {
    Some("ab").map(String::from).unwrap().len()
}

fn shared<T: Clone>(v: &[T]) -> Rc<[T]> {
    v.into()
}

fn moved<T>(v: Vec<T>) -> Rc<[T]> {
    Rc::from(v)
}

pub fn case_generic() -> i32 {
    shared(&[1, 2])[1] * 10 + moved(vec![5])[0]
}

fn chosen(first: bool) -> Rc<str> {
    if first {
        return "a".into();
    }
    match first {
        true => "bcd".into(),
        false => String::from("xy").into(),
    }
}

struct Record {
    name: Rc<str>,
    bytes: Box<[u8]>,
}

pub fn case_places_with_a_type() -> usize {
    let r = Record { name: "ab".into(), bytes: vec![1, 2, 3].into() };
    let v: Vec<Rc<str>> = vec!["a".into(), "bcd".into()];
    let a: [String; 2] = ["x".into(), 'y'.into()];
    chosen(true).len() + chosen(false).len() + r.name.len() * 10 + r.bytes.len() * 100 + v[1].len() * 1000
        + a[1].len() * 10000
}
