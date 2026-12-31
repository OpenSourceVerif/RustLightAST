// P. containers written with alloc

use std::alloc::{Layout, alloc, dealloc, realloc};
use std::ptr;

static mut DROPPED: i32 = 0;

struct D(i32);

impl Drop for D {
    fn drop(&mut self) {
        unsafe {
            DROPPED = DROPPED * 10 + self.0;
        }
    }
}

fn dropped() -> i32 {
    unsafe {
        let n: i32 = DROPPED;
        DROPPED = 0;
        n
    }
}

struct MyBox<T> {
    p: *mut T,
}

impl<T> MyBox<T> {
    fn new(x: T) -> MyBox<T> {
        unsafe {
            let p: *mut T = alloc(Layout::new::<T>()) as *mut T;
            p.write(x);
            MyBox { p: p }
        }
    }

    fn get(&self) -> &T {
        unsafe { &*self.p }
    }

    fn get_mut(&mut self) -> &mut T {
        unsafe { &mut *self.p }
    }

    fn into_inner(self) -> T {
        unsafe {
            let x: T = ptr::read(self.p);
            dealloc(self.p as *mut u8, Layout::new::<T>());
            std::mem::forget(self);
            x
        }
    }
}

impl<T> Drop for MyBox<T> {
    fn drop(&mut self) {
        unsafe {
            ptr::drop_in_place(self.p);
            dealloc(self.p as *mut u8, Layout::new::<T>());
        }
    }
}

struct MyVec<T> {
    start: *mut T,
    len: usize,
    capacity: usize,
}

impl<T> MyVec<T> {
    fn new() -> MyVec<T> {
        MyVec {
            start: ptr::null_mut(),
            len: 0,
            capacity: 0,
        }
    }

    fn grow(&mut self) {
        unsafe {
            if self.capacity == 0 {
                self.capacity = 2;
                self.start = alloc(Layout::array::<T>(2).unwrap()) as *mut T;
            } else {
                let old: Layout = Layout::array::<T>(self.capacity).unwrap();
                self.capacity *= 2;
                self.start = realloc(self.start as *mut u8, old, 2 * old.size()) as *mut T;
            }
        }
    }

    fn push(&mut self, x: T) {
        if self.len == self.capacity {
            self.grow();
        }
        unsafe {
            self.start.add(self.len).write(x);
        }
        self.len += 1;
    }

    fn pop(&mut self) -> Option<T> {
        if self.len == 0 {
            return None;
        }
        self.len -= 1;
        Some(unsafe { self.start.add(self.len).read() })
    }

    fn insert(&mut self, i: usize, x: T) {
        if self.len == self.capacity {
            self.grow();
        }
        unsafe {
            let p: *mut T = self.start.add(i);
            ptr::copy(p, p.add(1), self.len - i);
            p.write(x);
        }
        self.len += 1;
    }

    fn remove(&mut self, i: usize) -> T {
        self.len -= 1;
        unsafe {
            let p: *mut T = self.start.add(i);
            let x: T = p.read();
            ptr::copy(p.add(1), p, self.len - i);
            x
        }
    }

    fn slice(&self) -> &[T] {
        if self.len == 0 {
            return &[];
        }
        unsafe { std::slice::from_raw_parts(self.start, self.len) }
    }
}

impl<T> Drop for MyVec<T> {
    fn drop(&mut self) {
        if self.capacity != 0 {
            unsafe {
                for i in 0..self.len {
                    ptr::drop_in_place(self.start.add(i));
                }
                dealloc(
                    self.start as *mut u8,
                    Layout::array::<T>(self.capacity).unwrap(),
                );
            }
        }
    }
}

pub fn case_box() -> i32 {
    let mut b: MyBox<i32> = MyBox::new(5);
    *b.get_mut() += 1;
    *b.get()
}

pub fn case_box_drops_its_value() -> i32 {
    {
        let _a: MyBox<D> = MyBox::new(D(1));
        let _b: MyBox<(D, D)> = MyBox::new((D(2), D(3)));
    }
    dropped()
}

pub fn case_box_into_inner() -> i32 {
    {
        let b: MyBox<D> = MyBox::new(D(1));
        let _c: D = D(2);
        let _d: D = b.into_inner();
    }
    dropped()
}

pub fn case_box_in_a_box() -> i32 {
    let b: MyBox<MyBox<Box<i32>>> = MyBox::new(MyBox::new(Box::new(5)));
    **b.get().get()
}

pub fn case_vec_push_and_pop() -> i32 {
    let mut v: MyVec<i32> = MyVec::new();
    for i in 1..6 {
        v.push(i);
    }
    let x: i32 = v.pop().unwrap();
    v.push(7);
    x * 1000 + v.slice()[4] * 100 + v.slice()[0] * 10 + v.len as i32
}

pub fn case_vec_empty() -> bool {
    let mut v: MyVec<u64> = MyVec::new();
    v.pop().is_none() && v.slice().len() == 0
}

pub fn case_vec_insert_and_remove() -> [u8; 4] {
    let mut v: MyVec<u8> = MyVec::new();
    v.push(1);
    v.push(2);
    v.push(3);
    v.insert(1, 9);
    v.insert(4, 8);
    let x: u8 = v.remove(0);
    let s: &[u8] = v.slice();
    [x, s[0], s[1], s[3]]
}

pub fn case_vec_of_padded_elements() -> u32 {
    let mut v: MyVec<(u8, u32)> = MyVec::new();
    for i in 0..5 {
        v.push((i as u8, i * 10));
    }
    let x: (u8, u32) = v.slice()[3];
    x.0 as u32 + x.1
}

pub fn case_vec_drops_its_elements() -> i32 {
    {
        let mut v: MyVec<D> = MyVec::new();
        v.push(D(1));
        v.push(D(2));
        v.push(D(3));
        drop(v.remove(1));
    }
    dropped()
}

pub fn case_vec_of_vecs() -> i32 {
    let mut v: MyVec<MyVec<Box<i32>>> = MyVec::new();
    for i in 0..3 {
        let mut w: MyVec<Box<i32>> = MyVec::new();
        w.push(Box::new(i));
        w.push(Box::new(10 * i));
        v.push(w);
    }
    let w: MyVec<Box<i32>> = v.pop().unwrap();
    *w.slice()[1] + *v.slice()[1].slice()[0]
}
