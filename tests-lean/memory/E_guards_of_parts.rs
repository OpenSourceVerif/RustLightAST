// `Ref` and `RefMut` that lead to a part of the value: `map`, `filter_map`, `map_split`, `clone`.
use std::cell::{Ref, RefCell, RefMut};

use std::mem;

use std::panic::{catch_unwind, AssertUnwindSafe};

struct Pair { name: String, values: Vec<u32> }

fn pair() -> RefCell<Pair> { RefCell::new(Pair { name: String::from("abc"), values: vec![1, 2, 3, 4] }) }

fn second(c: &RefCell<Pair>) -> Ref<'_, u32> { Ref::map(c.borrow(), |p| &p.values[1]) }

fn values(c: &RefCell<Pair>) -> RefMut<'_, Vec<u32>> { RefMut::map(c.borrow_mut(), |p| &mut p.values) }

pub fn case_map() -> u32 {
    let c = pair();
    let r = second(&c);
    let busy = c.try_borrow_mut().is_err() as u32;
    let x = *r;
    drop(r);
    x * 100 + busy * 10 + c.try_borrow_mut().is_ok() as u32
}

pub fn case_map_mut() -> usize {
    let c = pair();
    {
        let mut v = values(&c);
        v.push(5);
        v[0] = 10;
    }
    let p = c.borrow();
    p.values.len() * 100 + p.values[0] as usize + p.name.len()
}

pub fn case_map_to_slice() -> u32 {
    let c = pair();
    let mut s: RefMut<[u32]> = RefMut::map(c.borrow_mut(), |p| &mut p.values[1..3]);
    s[0] = 7;
    s.swap(0, 1);
    let n = s.len() as u32;
    drop(s);
    let r: Ref<[u32]> = Ref::map(c.borrow(), |p| p.values.as_slice());
    n * 1000 + r[1] * 10 + r[2]
}

pub fn case_map_to_str() -> usize {
    let c = pair();
    let r: Ref<str> = Ref::map(c.borrow(), |p| &p.name[1..]);
    r.len() * 10 + (r.as_bytes()[1] == b'c') as usize
}

pub fn case_map_twice() -> u32 {
    let c = pair();
    let r = Ref::map(Ref::map(c.borrow(), |p| &p.values), |v| &v[3]);
    *r
}

pub fn case_map_elsewhere() -> u32 {
    static OTHER: u32 = 9;
    let c = pair();
    let r = Ref::map(c.borrow(), |_| &OTHER);
    let busy = c.try_borrow_mut().is_err() as u32;
    *r * 10 + busy
}

pub fn case_map_to_nothing() -> usize {
    let c = RefCell::new((5u32, ()));
    let r = Ref::map(c.borrow(), |p| &p.1);
    let _x: () = *r;
    mem::size_of_val(&r)
}

pub fn case_clone() -> u32 {
    let c = pair();
    let a = c.borrow();
    let b = Ref::clone(&a);
    drop(a);
    let busy = c.try_borrow_mut().is_err() as u32;
    let n = b.values[2];
    drop(b);
    n * 100 + busy * 10 + c.try_borrow_mut().is_ok() as u32
}

pub fn case_filter_map() -> u32 {
    let c = pair();
    let found = Ref::filter_map(c.borrow(), |p| p.values.iter().find(|x| **x > 2));
    let x = match found { Ok(r) => *r, Err(_) => 0 };
    let missing = Ref::filter_map(c.borrow(), |p| p.values.get(9));
    let n = match missing { Ok(_) => 0, Err(r) => r.values.len() as u32 };
    x * 100 + n * 10 + c.try_borrow_mut().is_ok() as u32
}

pub fn case_filter_map_mut() -> u32 {
    let c = pair();
    if let Ok(mut r) = RefMut::filter_map(c.borrow_mut(), |p| p.values.get_mut(2)) { *r += 50; }
    let x = match RefMut::filter_map(c.borrow_mut(), |p| p.values.get_mut(7)) { Ok(_) => 0, Err(mut p) => { p.values.push(6); p.values[2] } };
    x * 10 + c.borrow().values.len() as u32
}

pub fn case_map_split() -> usize {
    let c = pair();
    let (a, b) = Ref::map_split(c.borrow(), |p| (&p.name, &p.values));
    let n = a.len();
    drop(a);
    let busy = c.try_borrow_mut().is_err() as usize;
    let m = b.len();
    drop(b);
    n * 1000 + m * 100 + busy * 10 + c.try_borrow_mut().is_ok() as usize
}

pub fn case_map_split_mut() -> u32 {
    let c = RefCell::new([1u32, 2, 3, 4]);
    let (mut a, mut b) = RefMut::map_split(c.borrow_mut(), |s| s.split_at_mut(2));
    mem::swap(&mut a[0], &mut b[1]);
    drop(a);
    let busy = c.try_borrow().is_err() as u32;
    b[0] = 9;
    drop(b);
    let free = c.try_borrow().is_ok() as u32;
    let v = c.borrow();
    v[0] * 100000 + v[2] * 1000 + v[3] * 100 + busy * 10 + free
}

pub fn case_map_panics() -> u32 {
    let c = pair();
    let r = catch_unwind(AssertUnwindSafe(|| { let r = Ref::map(c.borrow(), |p| &p.values[8]); *r }));
    r.is_err() as u32 * 10 + c.try_borrow_mut().is_ok() as u32
}

pub fn case_raw_beside() -> u32 {
    let c = RefCell::new((1u32, 2u32));
    let mut r = RefMut::map(c.borrow_mut(), |p| &mut p.0);
    let other = unsafe { &raw mut (*c.as_ptr()).1 };
    unsafe { *other += 5; }
    *r += 1;
    unsafe { *other += *r; }
    drop(r);
    let p = c.borrow();
    p.0 * 10 + p.1
}

pub fn case_leaked() -> u32 {
    let c = pair();
    mem::forget(Ref::map(c.borrow(), |p| &p.values));
    c.try_borrow_mut().is_err() as u32 * 10 + c.try_borrow().is_ok() as u32
}
