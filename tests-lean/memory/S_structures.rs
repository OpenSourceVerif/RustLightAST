// Data structures and tricks of unsafe code.
use std::cell::{Cell, UnsafeCell};
use std::marker::PhantomData;
use std::mem::{self, MaybeUninit};
use std::ptr::{self, NonNull};

// An intrusive list, where the nodes are in an array on the stack.
struct Node { value: u32, next: Cell<*const Node> }
pub fn case_intrusive() -> u32 {
    let a: Node = Node { value: 1, next: Cell::new(ptr::null()) };
    let b: Node = Node { value: 2, next: Cell::new(&a) };
    let c: Node = Node { value: 3, next: Cell::new(&b) };
    let mut p: *const Node = &c;
    let mut s: u32 = 0;
    while !p.is_null() { unsafe { s = s * 10 + (*p).value; p = (*p).next.get(); } }
    s
}

// A tagged pointer: the lowest bit of an aligned address.
struct Tagged<'a> { p: *const u32, marker: PhantomData<&'a u32> }
impl<'a> Tagged<'a> {
    fn new(r: &'a u32, bit: bool) -> Tagged<'a> {
        Tagged { p: (r as *const u32).map_addr(|a: usize| a | bit as usize), marker: PhantomData }
    }
    fn bit(&self) -> bool { self.p.addr() & 1 == 1 }
    fn get(&self) -> &'a u32 { unsafe { &*self.p.map_addr(|a: usize| a & !1) } }
}
pub fn case_tagged() -> u32 {
    let x: u32 = 40;
    let t: Tagged = Tagged::new(&x, true);
    let u: Tagged = Tagged::new(&x, false);
    *t.get() + t.bit() as u32 + u.bit() as u32 + *u.get()
}

// The same with a number.
pub fn case_tagged_number() -> u32 {
    let b: Box<u32> = Box::new(6);
    let n: usize = Box::into_raw(b) as usize | 1;
    unsafe { let b: Box<u32> = Box::from_raw((n & !1) as *mut u32); *b + (n & 1) as u32 }
}

// A header in front of the elements.
#[repr(C)]
struct Header { len: usize, cap: usize }
struct Thin { p: NonNull<Header> }
impl Thin {
    fn new(xs: &[u16]) -> Thin {
        unsafe {
            let l: std::alloc::Layout = Thin::layout(xs.len());
            let p: *mut Header = std::alloc::alloc(l) as *mut Header;
            p.write(Header { len: xs.len(), cap: xs.len() });
            ptr::copy_nonoverlapping(xs.as_ptr(), p.add(1) as *mut u16, xs.len());
            Thin { p: NonNull::new(p).unwrap() }
        }
    }
    fn layout(n: usize) -> std::alloc::Layout {
        std::alloc::Layout::from_size_align(mem::size_of::<Header>() + n * 2, mem::align_of::<Header>()).unwrap()
    }
    fn as_slice(&self) -> &[u16] {
        unsafe { std::slice::from_raw_parts(self.p.as_ptr().add(1) as *const u16, (*self.p.as_ptr()).len) }
    }
}
impl Drop for Thin {
    fn drop(&mut self) { unsafe { let n: usize = (*self.p.as_ptr()).cap; std::alloc::dealloc(self.p.as_ptr() as *mut u8, Thin::layout(n)); } }
}
pub fn case_thin_slice() -> u32 {
    let t: Thin = Thin::new(&[1, 2, 3, 4]);
    let mut s: u32 = 0;
    for x in t.as_slice().iter() { s = s * 10 + *x as u32; }
    s
}

// A cell that is written once.
struct Once<T> { v: UnsafeCell<MaybeUninit<T>>, done: Cell<bool> }
impl<T> Once<T> {
    fn new() -> Once<T> { Once { v: UnsafeCell::new(MaybeUninit::uninit()), done: Cell::new(false) } }
    fn get<F: FnOnce() -> T>(&self, f: F) -> &T {
        if !self.done.get() { unsafe { (*self.v.get()).write(f()); } self.done.set(true); }
        unsafe { (*self.v.get()).assume_init_ref() }
    }
}
impl<T> Drop for Once<T> { fn drop(&mut self) { if self.done.get() { unsafe { self.v.get_mut().assume_init_drop(); } } } }
pub fn case_once() -> i32 {
    let c: Once<Box<i32>> = Once::new();
    let a: &Box<i32> = c.get(|| Box::new(4));
    let b: &Box<i32> = c.get(|| Box::new(5));
    **a + **b
}

// Two halves of a slice at once.
fn halves(s: &mut [i32]) -> (&mut [i32], &mut [i32]) {
    let n: usize = s.len() / 2;
    let p: *mut i32 = s.as_mut_ptr();
    unsafe { (std::slice::from_raw_parts_mut(p, n), std::slice::from_raw_parts_mut(p.add(n), n)) }
}
pub fn case_halves() -> i32 {
    let mut a: [i32; 4] = [1, 2, 3, 4];
    let (x, y): (&mut [i32], &mut [i32]) = halves(&mut a);
    mem::swap(&mut x[0], &mut y[1]);
    a[0] * 10 + a[3]
}

// A deque of the ends of a ring.
struct Ring<T> { buf: [MaybeUninit<T>; 4], head: usize, len: usize }
impl<T> Ring<T> {
    fn new() -> Ring<T> { Ring { buf: [const { MaybeUninit::uninit() }; 4], head: 0, len: 0 } }
    fn push(&mut self, x: T) -> bool {
        if self.len == 4 { return false; }
        self.buf[(self.head + self.len) % 4].write(x);
        self.len += 1;
        true
    }
    fn pop(&mut self) -> Option<T> {
        if self.len == 0 { return None; }
        let x: T = unsafe { self.buf[self.head].assume_init_read() };
        self.head = (self.head + 1) % 4;
        self.len -= 1;
        Some(x)
    }
}
impl<T> Drop for Ring<T> { fn drop(&mut self) { while let Some(x) = self.pop() { drop(x); } } }
pub fn case_ring() -> i32 {
    let mut r: Ring<Box<i32>> = Ring::new();
    r.push(Box::new(1)); r.push(Box::new(2)); r.push(Box::new(3));
    let a: i32 = *r.pop().unwrap();
    r.push(Box::new(4)); r.push(Box::new(5));
    let full: bool = !r.push(Box::new(6));
    a * 100 + *r.pop().unwrap() * 10 + full as i32
}

// A guard that writes back when it ends.
struct Restore<'a, T: Copy> { p: *mut T, old: T, marker: PhantomData<&'a mut T> }
impl<'a, T: Copy> Restore<'a, T> { fn new(r: &'a mut T) -> Restore<'a, T> { let p: *mut T = r; Restore { p, old: unsafe { *p }, marker: PhantomData } } }
impl<'a, T: Copy> Drop for Restore<'a, T> { fn drop(&mut self) { unsafe { *self.p = self.old; } } }
pub fn case_restore() -> i32 {
    let mut x: i32 = 3;
    { let g: Restore<i32> = Restore::new(&mut x); unsafe { *g.p = 9; } }
    x
}

// A closure behind two raw pointers.
struct Erased { data: *mut (), call: unsafe fn(*mut (), i32) -> i32, free: unsafe fn(*mut ()) }
unsafe fn call_it<F: FnMut(i32) -> i32>(p: *mut (), x: i32) -> i32 { unsafe { (*(p as *mut F))(x) } }
unsafe fn free_it<F>(p: *mut ()) { unsafe { drop(Box::from_raw(p as *mut F)); } }
fn erase<F: FnMut(i32) -> i32>(f: F) -> Erased {
    Erased { data: Box::into_raw(Box::new(f)) as *mut (), call: call_it::<F>, free: free_it::<F> }
}
impl Drop for Erased { fn drop(&mut self) { unsafe { (self.free)(self.data) } } }
pub fn case_erased() -> i32 {
    let mut n: i32 = 0;
    let e: Erased = erase(move |x: i32| { n += x; n });
    unsafe { (e.call)(e.data, 3); (e.call)(e.data, 4) }
}

// A graph with owners elsewhere.
struct Tree { value: i32, parent: *const Tree, children: Vec<Box<Tree>> }
pub fn case_parents() -> i32 {
    let mut root: Box<Tree> = Box::new(Tree { value: 1, parent: ptr::null(), children: Vec::new() });
    let p: *mut Tree = &mut *root;
    unsafe {
        (&mut (*p).children).push(Box::new(Tree { value: 2, parent: p, children: Vec::new() }));
        (&mut (*p).children).push(Box::new(Tree { value: 3, parent: p, children: Vec::new() }));
        let c: *const Tree = &*(&(*p).children)[1];
        (*c).value * 10 + (*(*c).parent).value
    }
}
