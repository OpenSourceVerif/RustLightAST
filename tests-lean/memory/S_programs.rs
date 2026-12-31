use std::alloc::{alloc, alloc_zeroed, dealloc, Layout};
use std::cell::{Cell, RefCell, UnsafeCell};
use std::marker::PhantomData;
use std::mem::{self, MaybeUninit};
use std::ptr::{self, NonNull};

struct Arena {
    start: *mut u8,
    size: usize,
    used: Cell<usize>,
}

impl Arena {
    fn new(size: usize) -> Arena {
        let layout = Layout::from_size_align(size, 16).unwrap();
        Arena { start: unsafe { alloc(layout) }, size, used: Cell::new(0) }
    }
    fn alloc<T>(&self, x: T) -> &mut T {
        let align = mem::align_of::<T>();
        let start = (self.used.get() + align - 1) & !(align - 1);
        let end = start + mem::size_of::<T>();
        assert!(end <= self.size);
        self.used.set(end);
        unsafe {
            let p = self.start.add(start) as *mut T;
            p.write(x);
            &mut *p
        }
    }
}

impl Drop for Arena {
    fn drop(&mut self) {
        unsafe { dealloc(self.start, Layout::from_size_align(self.size, 16).unwrap()) }
    }
}

struct Header {
    next: *mut Header,
    size: usize,
}

pub fn case_free_list() -> usize {
    let layout = Layout::array::<u64>(16).unwrap();
    unsafe {
        let heap = alloc_zeroed(layout);
        let a = heap as *mut Header;
        let b = heap.add(64) as *mut Header;
        a.write(Header { next: b, size: 64 });
        b.write(Header { next: ptr::null_mut(), size: 48 });
        let mut n = 0;
        let mut p = a;
        while !p.is_null() {
            n = n * 100 + (*p).size;
            p = (*p).next;
        }
        dealloc(heap, layout);
        n
    }
}

struct Node<T> {
    value: T,
    prev: Option<NonNull<Node<T>>>,
    next: Option<NonNull<Node<T>>>,
}

struct List<T> {
    head: Option<NonNull<Node<T>>>,
    tail: Option<NonNull<Node<T>>>,
    len: usize,
    marker: PhantomData<Box<Node<T>>>,
}

impl<T> List<T> {
    fn new() -> Self {
        List { head: None, tail: None, len: 0, marker: PhantomData }
    }
    fn push_back(&mut self, value: T) {
        let node = Box::new(Node { value, prev: self.tail, next: None });
        let p = NonNull::from(Box::leak(node));
        match self.tail {
            Some(mut t) => unsafe { t.as_mut().next = Some(p) },
            None => self.head = Some(p),
        }
        self.tail = Some(p);
        self.len += 1;
    }
    fn pop_front(&mut self) -> Option<T> {
        self.head.map(|p| unsafe {
            let node = Box::from_raw(p.as_ptr());
            self.head = node.next;
            match self.head {
                Some(h) => (*h.as_ptr()).prev = None,
                None => self.tail = None,
            }
            self.len -= 1;
            node.value
        })
    }
    fn front(&self) -> Option<&T> {
        self.head.map(|p| unsafe { &(*p.as_ptr()).value })
    }
    fn back_mut(&mut self) -> Option<&mut T> {
        self.tail.map(|p| unsafe { &mut (*p.as_ptr()).value })
    }
}

impl<T> Drop for List<T> {
    fn drop(&mut self) {
        while let Some(_) = self.pop_front() {}
    }
}

pub fn case_list() -> i32 {
    let mut l = List::new();
    for i in 1..5 {
        l.push_back(Box::new(i));
    }
    let a = l.pop_front().unwrap();
    if let Some(b) = l.back_mut() {
        **b += 10;
    }
    *a * 100 + **l.front().unwrap() * 10 + **l.back_mut().unwrap() + l.len as i32
}

struct Lazy<T> {
    value: UnsafeCell<MaybeUninit<T>>,
    ready: Cell<bool>,
}

impl<T> Lazy<T> {
    const fn new() -> Self {
        Lazy { value: UnsafeCell::new(MaybeUninit::uninit()), ready: Cell::new(false) }
    }
    fn get_or<F: FnOnce() -> T>(&self, f: F) -> &T {
        if !self.ready.get() {
            unsafe { (*self.value.get()).write(f()); }
            self.ready.set(true);
        }
        unsafe { (*self.value.get()).assume_init_ref() }
    }
}

impl<T> Drop for Lazy<T> {
    fn drop(&mut self) {
        if self.ready.get() {
            unsafe { self.value.get_mut().assume_init_drop(); }
        }
    }
}

pub fn case_lazy() -> i32 {
    let l: Lazy<Box<i32>> = Lazy::new();
    let a = **l.get_or(|| Box::new(5));
    let b = **l.get_or(|| Box::new(6));
    a * 10 + b
}

struct Ring<T, const N: usize> {
    data: [MaybeUninit<T>; N],
    head: usize,
    len: usize,
}

impl<T, const N: usize> Ring<T, N> {
    fn new() -> Self {
        Ring { data: [const { MaybeUninit::uninit() }; N], head: 0, len: 0 }
    }
    fn push(&mut self, x: T) -> Result<(), T> {
        if self.len == N {
            return Err(x);
        }
        let i = (self.head + self.len) % N;
        self.data[i].write(x);
        self.len += 1;
        Ok(())
    }
    fn pop(&mut self) -> Option<T> {
        if self.len == 0 {
            return None;
        }
        let x = unsafe { self.data[self.head].assume_init_read() };
        self.head = (self.head + 1) % N;
        self.len -= 1;
        Some(x)
    }
}

impl<T, const N: usize> Drop for Ring<T, N> {
    fn drop(&mut self) {
        while self.pop().is_some() {}
    }
}

pub fn case_ring() -> i32 {
    let mut r: Ring<Box<i32>, 3> = Ring::new();
    for i in 0..3 {
        let _ = r.push(Box::new(i));
    }
    let full = r.push(Box::new(7)).is_err();
    let a = r.pop().unwrap();
    let _ = r.push(Box::new(8));
    let b = r.pop().unwrap();
    *a * 100 + *b * 10 + full as i32
}

fn swap_bytes(a: *mut u8, b: *mut u8, n: usize) {
    unsafe {
        for i in 0..n {
            let t = *a.add(i);
            *a.add(i) = *b.add(i);
            *b.add(i) = t;
        }
    }
}

type Callback = unsafe extern "C" fn(*mut std::ffi::c_void, i32);

unsafe extern "C" fn add(state: *mut std::ffi::c_void, x: i32) {
    unsafe { *(state as *mut i32) += x; }
}

fn run(f: Callback, state: *mut std::ffi::c_void) {
    for i in 0..4 {
        unsafe { f(state, i) }
    }
}

pub fn case_callback() -> i32 {
    let mut n = 0i32;
    run(add, &raw mut n as *mut _);
    n
}

pub fn case_table() -> i32 {
    fn inc(x: i32) -> i32 { x + 1 }
    fn dbl(x: i32) -> i32 { x * 2 }
    let table: [fn(i32) -> i32; 2] = [inc, dbl];
    let p = table.as_ptr();
    unsafe { (*p.add(1))((*p)(4)) }
}

pub fn case_refcell_pointer() -> i32 {
    let c = RefCell::new(5);
    let p = c.as_ptr();
    unsafe { *p += 1; }
    *c.borrow_mut() += 1;
    unsafe { *p }
}

pub fn case_tagged() -> usize {
    let b = Box::into_raw(Box::new(77u32));
    let tagged = b.map_addr(|a| a | 1);
    let tag = tagged.addr() & 1;
    let back = tagged.map_addr(|a| a & !1);
    unsafe {
        let v = *back as usize;
        drop(Box::from_raw(back));
        v * 10 + tag
    }
}

pub fn case_exposed() -> i32 {
    let mut x = 4;
    let n = &raw mut x as usize;
    let p = n as *mut i32;
    unsafe { *p += 3; }
    x
}
