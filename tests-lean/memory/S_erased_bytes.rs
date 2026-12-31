// Values of any type that are kept as bytes, with functions that know the type.
use std::alloc::{alloc, dealloc, Layout};

use std::cell::{Cell, RefCell};

use std::mem::{self, ManuallyDrop, MaybeUninit};

use std::ptr;

use std::rc::Rc;

struct Blob { data: *mut u8, layout: Layout, drop: unsafe fn(*mut u8) }

unsafe fn drop_as<T>(p: *mut u8) { unsafe { ptr::drop_in_place(p as *mut T) } }

impl Blob {
    fn new<T>(x: T) -> Blob {
        let layout = Layout::new::<T>();
        let data = if layout.size() == 0 { layout.align() as *mut u8 } else { unsafe { alloc(layout) } };
        let x = ManuallyDrop::new(x);
        unsafe { ptr::copy_nonoverlapping(&raw const x as *const u8, data, mem::size_of::<T>()); }
        Blob { data, layout, drop: drop_as::<T> }
    }
    unsafe fn get<T>(&self) -> &T { unsafe { &*(self.data as *const T) } }
    unsafe fn take<T>(self) -> T {
        let mut x = MaybeUninit::<T>::uninit();
        unsafe {
            ptr::copy_nonoverlapping(self.data, x.as_mut_ptr() as *mut u8, mem::size_of::<T>());
            if self.layout.size() != 0 { dealloc(self.data, self.layout); }
            mem::forget(self);
            x.assume_init()
        }
    }
}

impl Drop for Blob {
    fn drop(&mut self) { unsafe { (self.drop)(self.data); if self.layout.size() != 0 { dealloc(self.data, self.layout); } } }
}

pub fn case_vec() -> u32 {
    let b = Blob::new(vec![1u32, 2, 3]); unsafe { b.get::<Vec<u32>>()[1] + b.take::<Vec<u32>>().len() as u32 }
}

pub fn case_string() -> usize {
    let b = Blob::new(String::from("abc")); unsafe { b.get::<String>().len() + b.take::<String>().len() }
}

pub fn case_rc() -> u32 {
    let r = Rc::new(Cell::new(4u32)); let b = Blob::new(r.clone());
    unsafe { b.get::<Rc<Cell<u32>>>().set(5); }
    let n = Rc::strong_count(&r) as u32; drop(b); r.get() * 10 + n + Rc::strong_count(&r) as u32
}

pub fn case_box() -> u32 {
    let b = Blob::new(Box::new(7u32)); unsafe { **b.get::<Box<u32>>() + *b.take::<Box<u32>>() }
}

pub fn case_dropped() -> u32 {
    let r = Rc::new(RefCell::new(1u32));
    struct D(Rc<RefCell<u32>>); impl Drop for D { fn drop(&mut self) { *self.0.borrow_mut() += 10; } }
    let b = Blob::new((D(r.clone()), vec![D(r.clone())])); drop(b); let x = *r.borrow(); x
}

pub fn case_option_vec() -> usize {
    let b = Blob::new(Some(vec![1u8])); unsafe { b.take::<Option<Vec<u8>>>().map(|v| v.len()).unwrap_or(9) }
}

pub fn case_none_vec() -> usize {
    let b = Blob::new(None::<Vec<u8>>); unsafe { b.take::<Option<Vec<u8>>>().map(|v| v.len()).unwrap_or(9) }
}

pub fn case_refcell() -> u32 {
    let b = Blob::new(RefCell::new(3u32)); unsafe { *b.get::<RefCell<u32>>().borrow_mut() += 1; let x = *b.get::<RefCell<u32>>().borrow(); x }
}

pub fn case_empty_vec() -> usize {
    let b = Blob::new(Vec::<u32>::new()); unsafe { let mut v = b.take::<Vec<u32>>(); v.push(1); v.len() }
}

pub fn case_swap_bytes_of_vecs() -> usize {
    let mut a = vec![1u8, 2]; let mut b = vec![3u8];
    unsafe { ptr::swap_nonoverlapping(&raw mut a as *mut u8, &raw mut b as *mut u8, mem::size_of::<Vec<u8>>()); }
    a.len() * 10 + b.len()
}

pub fn case_vec_in_words() -> usize {
    let a = ManuallyDrop::new(vec![1u8, 2]); let mut b = MaybeUninit::<Vec<u8>>::uninit();
    unsafe { let p = &raw const a as *const usize; let q = b.as_mut_ptr() as *mut MaybeUninit<usize>;
        for i in 0..3 { q.add(i).write((p as *const MaybeUninit<usize>).add(i).read()); }
        b.assume_init().len() }
}

pub fn case_guard() -> u32 {
    let c = RefCell::new(1u32); { let b = Blob::new(c.borrow_mut()); drop(b); } let x = *c.borrow(); x
}

pub fn case_iterator() -> u32 {
    let b = Blob::new(vec![1u32, 2, 3].into_iter()); unsafe { let mut i = b.take::<std::vec::IntoIter<u32>>(); i.next().unwrap() + i.next().unwrap() }
}

pub fn case_range() -> u32 {
    let b = Blob::new(3u32..7); unsafe { let mut i = b.take::<std::ops::Range<u32>>(); i.next().unwrap() + i.next().unwrap() }
}
