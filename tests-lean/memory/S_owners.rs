// Containers with raw pointers: an arena, a slab of unions, a queue with a tail pointer, a value that is made once, a pointer into the same struct.
use std::cell::{Cell, RefCell, UnsafeCell};
use std::marker::PhantomData;
use std::mem::{self, ManuallyDrop, MaybeUninit};
use std::ptr::{self, NonNull};
use std::rc::Rc;

// intrusive list in an arena of MaybeUninit
struct Arena<T, const N: usize> { items: [MaybeUninit<T>; N], used: usize }
impl<T, const N: usize> Arena<T, N> {
    fn new() -> Self { Arena { items: [const { MaybeUninit::uninit() }; N], used: 0 } }
    fn put(&mut self, x: T) -> Option<NonNull<T>> {
        if self.used == N { return None; }
        let p: *mut T = self.items[self.used].as_mut_ptr();
        unsafe { p.write(x); }
        self.used += 1;
        NonNull::new(p)
    }
}
impl<T, const N: usize> Drop for Arena<T, N> {
    fn drop(&mut self) {
        let base: *mut MaybeUninit<T> = self.items.as_mut_ptr();
        for i in 0..self.used { unsafe { ptr::drop_in_place((*base.add(i)).as_mut_ptr()); } }
    }
}

struct Count<'a>(&'a Cell<u32>, u32);
impl<'a> Drop for Count<'a> { fn drop(&mut self) { self.0.set(self.0.get() + self.1); } }

pub fn case_arena() -> u32 {
    let n: Cell<u32> = Cell::new(0);
    {
        let mut a: Arena<Count, 3> = Arena::new();
        a.put(Count(&n, 1));
        a.put(Count(&n, 10));
        let more: bool = a.put(Count(&n, 100)).is_some() && a.put(Count(&n, 1000)).is_none();
        if !more { n.set(5); }
    }
    n.get()
}

// a tagged pointer enum by hand
#[repr(C)]
union Slot { free: usize, value: ManuallyDrop<Box<u32>> }
struct Slab { slots: Vec<Slot>, free: usize }
impl Slab {
    fn insert(&mut self, v: u32) -> usize {
        if self.free == usize::MAX {
            self.slots.push(Slot { value: ManuallyDrop::new(Box::new(v)) });
            self.slots.len() - 1
        } else {
            let i: usize = self.free;
            self.free = unsafe { self.slots[i].free };
            self.slots[i].value = ManuallyDrop::new(Box::new(v));
            i
        }
    }
    fn remove(&mut self, i: usize) -> u32 {
        let b: Box<u32> = unsafe { ManuallyDrop::take(&mut self.slots[i].value) };
        self.slots[i].free = self.free;
        self.free = i;
        *b
    }
}

pub fn case_slab() -> u32 {
    let mut s: Slab = Slab { slots: Vec::new(), free: usize::MAX };
    let a: usize = s.insert(1);
    let b: usize = s.insert(2);
    let c: usize = s.insert(3);
    let mut r: u32 = s.remove(b);
    let d: usize = s.insert(4);
    r = r * 10 + (d == b) as u32;
    r = r * 10 + s.remove(a);
    r = r * 10 + s.remove(d);
    r * 10 + s.remove(c)
}

// queue with a tail pointer
struct Node { v: u32, next: Option<Box<Node>> }
struct Queue { head: Option<Box<Node>>, tail: *mut Node }
impl Queue {
    fn push(&mut self, v: u32) {
        let mut n: Box<Node> = Box::new(Node { v, next: None });
        let raw: *mut Node = &mut *n;
        if self.tail.is_null() { self.head = Some(n); } else { unsafe { (*self.tail).next = Some(n); } }
        self.tail = raw;
    }
    fn pop(&mut self) -> Option<u32> {
        self.head.take().map(|n| {
            let n: Node = *n;
            self.head = n.next;
            if self.head.is_none() { self.tail = ptr::null_mut(); }
            n.v
        })
    }
}

struct RawNode { v: u32, next: *mut RawNode }
struct RawQueue { head: *mut RawNode, tail: *mut RawNode, owns: PhantomData<Box<RawNode>> }
impl RawQueue {
    fn push(&mut self, v: u32) {
        let n: *mut RawNode = Box::into_raw(Box::new(RawNode { v, next: ptr::null_mut() }));
        if self.tail.is_null() { self.head = n; } else { unsafe { (*self.tail).next = n; } }
        self.tail = n;
    }
    fn pop(&mut self) -> Option<u32> {
        if self.head.is_null() { return None; }
        let n: Box<RawNode> = unsafe { Box::from_raw(self.head) };
        self.head = n.next;
        if self.head.is_null() { self.tail = ptr::null_mut(); }
        Some(n.v)
    }
}
impl Drop for RawQueue { fn drop(&mut self) { while let Some(_) = self.pop() {} } }

pub fn case_raw_queue() -> u32 {
    let mut q: RawQueue = RawQueue { head: ptr::null_mut(), tail: ptr::null_mut(), owns: PhantomData };
    q.push(1);
    q.push(2);
    let a: u32 = q.pop().unwrap();
    q.push(3);
    q.push(4);
    a * 100 + q.pop().unwrap() * 10 + q.pop().unwrap()
}

// a once cell
struct Once<T> { cell: UnsafeCell<Option<T>> }
impl<T> Once<T> {
    fn get_or<F: FnOnce() -> T>(&self, f: F) -> &T {
        unsafe {
            if (*self.cell.get()).is_none() { *self.cell.get() = Some(f()); }
            match &*self.cell.get() { Some(x) => x, None => std::hint::unreachable_unchecked() }
        }
    }
}

pub fn case_once() -> u32 {
    let o: Once<Vec<u32>> = Once { cell: UnsafeCell::new(None) };
    let a: &Vec<u32> = o.get_or(|| vec![1, 2, 3]);
    let b: &Vec<u32> = o.get_or(|| vec![9]);
    a[2] * 10 + b.len() as u32 + ptr::eq(a, b) as u32 * 100
}

// self reference
struct Own { text: Vec<u8>, part: *const [u8] }
pub fn case_self_reference() -> usize {
    let mut o: Own = Own { text: vec![1, 2, 3, 4], part: ptr::slice_from_raw_parts(ptr::null(), 0) };
    o.part = &raw const o.text[1..3];
    let moved: Own = o;
    let s: &[u8] = unsafe { &*moved.part };
    s.len() * 10 + s[1] as usize + moved.text.len() * 100
}

// swapping halves through a matrix of cells
pub fn case_cells() -> u32 {
    let mut m: [[u32; 3]; 3] = [[1, 2, 3], [4, 5, 6], [7, 8, 9]];
    let c: &Cell<[[u32; 3]; 3]> = Cell::from_mut(&mut m);
    let p: *mut u32 = c.as_ptr() as *mut u32;
    for i in 0..3usize { for j in 0..i { unsafe { ptr::swap(p.add(3 * i + j), p.add(3 * j + i)); } } }
    m[0][2] * 100 + m[1][0] * 10 + m[2][1]
}

pub fn case_refcell_raw() -> u32 {
    let r: Rc<RefCell<Vec<u32>>> = Rc::new(RefCell::new(vec![1]));
    let p: *mut Vec<u32> = r.as_ptr();
    unsafe { (*p).push(5); }
    let s: Rc<RefCell<Vec<u32>>> = r.clone();
    s.borrow_mut().push(7);
    let v: Vec<u32> = mem::take(&mut *r.borrow_mut());
    v[0] * 100 + v[1] * 10 + v[2] + r.borrow().len() as u32
}
