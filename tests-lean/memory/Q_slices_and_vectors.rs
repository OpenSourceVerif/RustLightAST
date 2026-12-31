// Functions of slices, `Vec`, `MaybeUninit` and atomic pointers that are written with raw pointers in the standard library.
use std::cell::{Cell, RefCell};

use std::mem::{self, MaybeUninit};

use std::ptr;

use std::rc::Rc;

use std::sync::atomic::{AtomicPtr, Ordering};

struct D<'a>(&'a Cell<u32>, u32);

impl<'a> Drop for D<'a> {
    fn drop(&mut self) { self.0.set(self.0.get() * 10 + self.1); }
}

fn one(x: u32) -> u32 { x + 1 }

fn two(x: u32) -> u32 { x + 2 }

pub fn case_copy_into_uninit() -> u32 {
    let mut b = [const { MaybeUninit::<u32>::uninit() }; 3];
    let s = b.write_copy_of_slice(&[1, 2, 3]);
    s[1] += 5;
    unsafe { b.assume_init_ref()[1] + b[2].assume_init() }
}

pub fn case_clone_into_uninit() -> usize {
    let mut b = [const { MaybeUninit::<Vec<u32>>::uninit() }; 2];
    let s = b.write_clone_of_slice(&[vec![1], vec![2, 3]]);
    let n = s[0].len() * 10 + s[1].len();
    unsafe { ptr::drop_in_place(b.assume_init_mut()); }
    n
}

pub fn case_zeroed_boxes() -> u32 {
    let b = Box::<u32>::new_zeroed();
    let s = Box::<[u16]>::new_zeroed_slice(3);
    unsafe { *b.assume_init() + 7 + s[2].assume_init() as u32 }
}

pub fn case_replace_with() -> u32 {
    let c = RefCell::new(3u32);
    let old = c.replace_with(|x| { *x += 1; *x * 2 });
    old * 10 + *c.borrow()
}

pub fn case_first_and_rest() -> i32 {
    let mut a = [1, 2, 3];
    if let Some((x, rest)) = a.split_first_mut() { *x += rest[1]; rest[0] = *x; }
    if let Some((x, rest)) = a.split_last_mut() { rest[0] = *x * 2; }
    *a.last_mut().unwrap() = 9;
    a[0] * 100 + a[1] * 10 + a[2]
}

pub fn case_split_checked() -> usize {
    let mut a = [1u8, 2, 3];
    let n = a.split_at_checked(4).is_none() as usize;
    let (x, y) = a.split_at_mut_checked(1).unwrap();
    mem::swap(&mut x[0], &mut y[1]);
    n * 100 + a[0] as usize * 10 + a[2] as usize
}

pub fn case_element_offset() -> usize {
    let a = [1u32, 2, 3];
    let r = &a[2];
    let other = 5u32;
    a.element_offset(r).unwrap() + a.element_offset(&other).is_none() as usize * 10
}

pub fn case_swap_with_slice() -> i32 {
    let mut a = [1, 2, 3, 4];
    let (x, y) = a.split_at_mut(2);
    x.swap_with_slice(y);
    a[0] * 1000 + a[1] * 100 + a[2] * 10 + a[3]
}

pub fn case_chunks_of_an_array() -> i32 {
    let mut a = [1, 2, 3, 4, 5];
    let (c, rest) = a.as_chunks_mut::<2>();
    c[1][0] = 7;
    rest[0] = c.len() as i32;
    let f: &[i32; 3] = a.first_chunk::<3>().unwrap();
    f[2] * 100 + a[4] * 10 + a.as_array::<4>().is_none() as i32
}

pub fn case_retain() -> u32 {
    let c = Cell::new(0);
    let mut v = vec![D(&c, 1), D(&c, 2), D(&c, 3), D(&c, 4)];
    v.retain(|d| d.1 % 2 == 0);
    let n = v.len() as u32 * 1000 + v[0].1 * 10 + v[1].1;
    let m = c.get();
    drop(v);
    n + m * 10000 + c.get() % 100
}

pub fn case_drain() -> u32 {
    let c = Cell::new(0);
    let mut v = vec![D(&c, 1), D(&c, 2), D(&c, 3), D(&c, 4), D(&c, 5)];
    {
        let mut i = v.drain(1..4);
        let x = i.next().unwrap();
        let y = i.next_back().unwrap();
        c.set(x.1 * 10 + y.1);
    }
    let n = v.len() as u32 * 100 + v[0].1 * 10 + v[1].1;
    let m = c.get();
    mem::forget(v);
    m * 1000 + n
}

pub fn case_drain_forgotten() -> usize {
    let mut v = vec![Box::new(1), Box::new(2), Box::new(3)];
    mem::forget(v.drain(1..));
    v.len()
}

pub fn case_split_off() -> usize {
    let mut v = vec![String::from("a"), String::from("bc"), String::from("def")];
    let w = v.split_off(1);
    v.len() * 100 + w.len() * 10 + w[1].len()
}

pub fn case_resize_with() -> u32 {
    let mut n = 0;
    let mut v: Vec<Box<u32>> = Vec::new();
    v.resize_with(3, || { n += 1; Box::new(n) });
    v.resize_with(2, || Box::new(9));
    *v[0] * 10 + *v[1] + v.len() as u32 * 100
}

pub fn case_retain_panics() -> u32 {
    let c = Cell::new(0);
    let mut v = vec![D(&c, 1), D(&c, 2), D(&c, 3), D(&c, 4)];
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| v.retain(|d| if d.1 == 3 { panic!("three") } else { d.1 == 2 })));
    v.len() as u32 * 10 + r.is_err() as u32
}

pub fn case_tagged_atomic() -> u32 {
    let mut x = [5u32, 6];
    let a = AtomicPtr::new(&raw mut x[0]);
    a.fetch_or(1, Ordering::Relaxed);
    let tag = a.load(Ordering::Relaxed).addr() & 1;
    a.fetch_and(!1, Ordering::Relaxed);
    a.fetch_ptr_add(1, Ordering::Relaxed);
    unsafe { *a.load(Ordering::Relaxed) * 10 + tag as u32 }
}

pub fn case_function_addresses() -> bool {
    let (f, g): (fn(u32) -> u32, fn(u32) -> u32) = (one, two);
    ptr::fn_addr_eq(f, f) && !ptr::fn_addr_eq(f, g)
}

pub fn case_distance_in_bytes() -> usize {
    let a = [1u64, 2, 3];
    let p = &raw const a[0];
    unsafe { (&raw const a[2]).byte_offset_from_unsigned(p) }
}

pub fn case_clone_in_rc() -> u32 {
    let r: Rc<Cell<u32>> = Rc::new(Cell::new(1));
    let mut b = [const { MaybeUninit::<Rc<Cell<u32>>>::uninit() }; 2];
    b.write_clone_of_slice(&[r.clone(), r.clone()]);
    let n = Rc::strong_count(&r) as u32;
    unsafe { ptr::drop_in_place(b.assume_init_mut()); }
    n * 10 + Rc::strong_count(&r) as u32
}
