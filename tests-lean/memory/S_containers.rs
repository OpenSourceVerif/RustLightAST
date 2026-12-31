// S. containers as they are written with raw pointers and MaybeUninit

use std::alloc::{Layout, alloc, dealloc, realloc};
use std::cell::{Cell, RefCell};
use std::marker::PhantomData;
use std::mem::{self, MaybeUninit};
use std::ops::{Deref, DerefMut};
use std::ptr::{self, NonNull};
use std::rc::Rc;

// A vector without null pointers, that can be used as a slice.
struct MyVec<T> {
    start: NonNull<T>,
    capacity: usize,
    len: usize,
    owned: PhantomData<T>,
}

impl<T> MyVec<T> {
    fn new() -> MyVec<T> {
        MyVec {
            start: NonNull::dangling(),
            capacity: 0,
            len: 0,
            owned: PhantomData,
        }
    }

    fn grow(&mut self) {
        let capacity: usize = if self.capacity == 0 {
            1
        } else {
            2 * self.capacity
        };
        let new: Layout = Layout::array::<T>(capacity).unwrap();
        let p: *mut u8 = if self.capacity == 0 {
            unsafe { alloc(new) }
        } else {
            let old: Layout = Layout::array::<T>(self.capacity).unwrap();
            unsafe { realloc(self.start.as_ptr() as *mut u8, old, new.size()) }
        };
        self.start = NonNull::new(p as *mut T).unwrap();
        self.capacity = capacity;
    }

    fn push(&mut self, x: T) {
        if self.len == self.capacity {
            self.grow();
        }
        unsafe {
            ptr::write(self.start.as_ptr().add(self.len), x);
        }
        self.len += 1;
    }

    fn into_iter(self) -> IntoIter<T> {
        let start: *mut T = self.start.as_ptr();
        let iter: IntoIter<T> = IntoIter {
            block: self.start,
            capacity: self.capacity,
            start: start,
            end: if self.capacity == 0 {
                start
            } else {
                unsafe { start.add(self.len) }
            },
        };
        mem::forget(self);
        iter
    }
}

impl<T> Deref for MyVec<T> {
    type Target = [T];
    fn deref(&self) -> &[T] {
        unsafe { std::slice::from_raw_parts(self.start.as_ptr(), self.len) }
    }
}

impl<T> DerefMut for MyVec<T> {
    fn deref_mut(&mut self) -> &mut [T] {
        unsafe { std::slice::from_raw_parts_mut(self.start.as_ptr(), self.len) }
    }
}

impl<T> Drop for MyVec<T> {
    fn drop(&mut self) {
        if self.capacity != 0 {
            unsafe {
                for i in 0..self.len {
                    ptr::drop_in_place(self.start.as_ptr().add(i));
                }
                dealloc(
                    self.start.as_ptr() as *mut u8,
                    Layout::array::<T>(self.capacity).unwrap(),
                );
            }
        }
    }
}

struct IntoIter<T> {
    block: NonNull<T>,
    capacity: usize,
    start: *const T,
    end: *const T,
}

impl<T> IntoIter<T> {
    fn next(&mut self) -> Option<T> {
        if self.start == self.end {
            return None;
        }
        unsafe {
            let x: T = ptr::read(self.start);
            self.start = self.start.add(1);
            Some(x)
        }
    }

    fn next_back(&mut self) -> Option<T> {
        if self.start == self.end {
            return None;
        }
        unsafe {
            self.end = self.end.sub(1);
            Some(ptr::read(self.end))
        }
    }
}

impl<T> Drop for IntoIter<T> {
    fn drop(&mut self) {
        while let Some(x) = self.next() {
            drop(x);
        }
        if self.capacity != 0 {
            unsafe {
                dealloc(
                    self.block.as_ptr() as *mut u8,
                    Layout::array::<T>(self.capacity).unwrap(),
                );
            }
        }
    }
}

pub fn case_vec_as_slice() -> i32 {
    let mut v: MyVec<i32> = MyVec::new();
    for i in 1..6 {
        v.push(i);
    }
    v[1] = 7;
    let s: &[i32] = &v[1..];
    s[0] * 100 + s[3] * 10 + v.len() as i32
}

pub fn case_vec_empty() -> usize {
    let v: MyVec<u64> = MyVec::new();
    v.len()
}

pub fn case_vec_into_iter() -> i32 {
    let mut v: MyVec<Box<i32>> = MyVec::new();
    for i in 1..7 {
        v.push(Box::new(i));
    }
    let mut it: IntoIter<Box<i32>> = v.into_iter();
    let a: i32 = *it.next().unwrap();
    let b: i32 = *it.next_back().unwrap();
    let c: i32 = *it.next().unwrap();
    a * 100 + b * 10 + c
}

pub fn case_vec_counts_its_owners() -> [usize; 3] {
    let r: Rc<i32> = Rc::new(1);
    let mut v: MyVec<Rc<i32>> = MyVec::new();
    for _ in 0..3 {
        v.push(Rc::clone(&r));
    }
    let all: usize = Rc::strong_count(&r);
    let mut it: IntoIter<Rc<i32>> = v.into_iter();
    drop(it.next());
    let rest: usize = Rc::strong_count(&r);
    drop(it);
    [all, rest, Rc::strong_count(&r)]
}

// The elements from `head` on, and from the start again, are there.
struct RingBuffer<T> {
    items: [MaybeUninit<T>; 8],
    head: usize,
    len: usize,
}

impl<T> RingBuffer<T> {
    fn new() -> RingBuffer<T> {
        let items: MaybeUninit<[MaybeUninit<T>; 8]> = MaybeUninit::uninit();
        RingBuffer {
            items: unsafe { items.assume_init() },
            head: 0,
            len: 0,
        }
    }

    fn push(&mut self, x: T) -> bool {
        if self.len == 8 {
            return false;
        }
        self.items[(self.head + self.len) % 8].write(x);
        self.len += 1;
        true
    }

    fn pop(&mut self) -> Option<T> {
        if self.len == 0 {
            return None;
        }
        let x: T = unsafe { self.items[self.head].as_ptr().read() };
        self.head = (self.head + 1) % 8;
        self.len -= 1;
        Some(x)
    }

    fn get(&self, i: usize) -> Option<&T> {
        if i < self.len {
            Some(unsafe { &*self.items[(self.head + i) % 8].as_ptr() })
        } else {
            None
        }
    }
}

impl<T> Drop for RingBuffer<T> {
    fn drop(&mut self) {
        while let Some(x) = self.pop() {
            drop(x);
        }
    }
}

pub fn case_ring_buffer() -> i32 {
    let mut r: RingBuffer<Box<i32>> = RingBuffer::new();
    for i in 0..6 {
        r.push(Box::new(i));
    }
    let mut n: i32 = 0;
    for _ in 0..5 {
        n += *r.pop().unwrap();
    }
    for i in 0..9 {
        r.push(Box::new(10 * i));
    }
    let x: i32 = **r.get(0).unwrap();
    let y: i32 = **r.get(7).unwrap();
    n * 10000 + x * 1000 + y * 10 + r.len as i32
}

pub fn case_ring_buffer_drops_the_rest() -> usize {
    let a: Rc<i32> = Rc::new(1);
    {
        let mut r: RingBuffer<Rc<i32>> = RingBuffer::new();
        for _ in 0..8 {
            r.push(Rc::clone(&a));
        }
        r.pop();
        r.push(Rc::clone(&a));
    }
    Rc::strong_count(&a)
}

// The references have the lifetime of the arena, and lead into its blocks.
struct Arena<T> {
    blocks: RefCell<Vec<*mut T>>,
    used: Cell<usize>,
}

const BLOCK: usize = 4;

impl<T> Arena<T> {
    fn new() -> Arena<T> {
        Arena {
            blocks: RefCell::new(Vec::new()),
            used: Cell::new(BLOCK),
        }
    }

    fn put(&self, x: T) -> &mut T {
        if self.used.get() == BLOCK {
            let block: *mut u8 = unsafe { alloc(Layout::array::<T>(BLOCK).unwrap()) };
            self.blocks.borrow_mut().push(block as *mut T);
            self.used.set(0);
        }
        let i: usize = self.used.get();
        self.used.set(i + 1);
        let blocks = self.blocks.borrow();
        unsafe {
            let p: *mut T = blocks[blocks.len() - 1].add(i);
            p.write(x);
            &mut *p
        }
    }
}

impl<T> Drop for Arena<T> {
    fn drop(&mut self) {
        let mut n: usize = self.used.get();
        while let Some(block) = self.blocks.get_mut().pop() {
            unsafe {
                for i in 0..n {
                    ptr::drop_in_place(block.add(i));
                }
                dealloc(block as *mut u8, Layout::array::<T>(BLOCK).unwrap());
            }
            n = BLOCK;
        }
    }
}

pub fn case_arena() -> i32 {
    let arena: Arena<i32> = Arena::new();
    let a: &mut i32 = arena.put(1);
    for i in 0..9 {
        arena.put(i);
    }
    let b: &mut i32 = arena.put(5);
    *a += 1;
    *b += *a;
    *a * 10 + *b
}

pub fn case_arena_drops_its_values() -> usize {
    let r: Rc<i32> = Rc::new(1);
    let arena: Arena<Rc<i32>> = Arena::new();
    for _ in 0..6 {
        arena.put(Rc::clone(&r));
    }
    let n: usize = Rc::strong_count(&r);
    drop(arena);
    n * 10 + Rc::strong_count(&r)
}

// A node of a graph, whose neighbour is in the same arena
struct Vertex {
    value: i32,
    next: *const Vertex,
}

pub fn case_cycle_in_an_arena() -> i32 {
    let arena: Arena<Vertex> = Arena::new();
    let a: *mut Vertex = arena.put(Vertex {
        value: 1,
        next: ptr::null(),
    });
    let b: *mut Vertex = arena.put(Vertex { value: 2, next: a });
    let mut n: i32 = 0;
    unsafe {
        (*a).next = b;
        let mut v: *const Vertex = a;
        for _ in 0..5 {
            n = n * 10 + (*v).value;
            v = (*v).next;
        }
    }
    n
}

// Text with a gap at the cursor, where the next bytes go
struct GapBuffer {
    text: Vec<u8>,
    start: usize,
    end: usize,
}

impl GapBuffer {
    fn new(size: usize) -> GapBuffer {
        GapBuffer {
            text: vec![0; size],
            start: 0,
            end: size,
        }
    }

    fn insert(&mut self, b: u8) {
        self.text[self.start] = b;
        self.start += 1;
    }

    fn move_to(&mut self, cursor: usize) {
        let p: *mut u8 = self.text.as_mut_ptr();
        unsafe {
            if cursor < self.start {
                let n: usize = self.start - cursor;
                ptr::copy(p.add(cursor), p.add(self.end - n), n);
                self.start -= n;
                self.end -= n;
            } else {
                let n: usize = cursor - self.start;
                ptr::copy(p.add(self.end), p.add(self.start), n);
                self.start += n;
                self.end += n;
            }
        }
    }

    fn digits(&self) -> u32 {
        let mut n: u32 = 0;
        for i in 0..self.text.len() {
            if i < self.start || i >= self.end {
                n = n * 10 + self.text[i] as u32;
            }
        }
        n
    }
}

pub fn case_gap_buffer() -> [u32; 3] {
    let mut g: GapBuffer = GapBuffer::new(8);
    for b in 1..6 {
        g.insert(b);
    }
    g.move_to(1);
    g.insert(9);
    let first: u32 = g.digits();
    g.move_to(5);
    g.insert(8);
    let second: u32 = g.digits();
    g.move_to(0);
    g.insert(7);
    [first, second, g.digits()]
}

fn split_at_mut<T>(s: &mut [T], mid: usize) -> (&mut [T], &mut [T]) {
    let n: usize = s.len();
    let p: *mut T = s.as_mut_ptr();
    if mid > n {
        panic!("mid > len");
    }
    unsafe {
        (
            std::slice::from_raw_parts_mut(p, mid),
            std::slice::from_raw_parts_mut(p.add(mid), n - mid),
        )
    }
}

pub fn case_split_at_mut() -> [i32; 4] {
    let mut a: [i32; 4] = [1, 2, 3, 4];
    let (x, y): (&mut [i32], &mut [i32]) = split_at_mut(&mut a, 1);
    x[0] = y[2];
    y[0] += x[0];
    y[1] *= 2;
    a
}

pub fn case_split_at_the_end() -> usize {
    let mut a: [i32; 2] = [1, 2];
    let (x, y): (&mut [i32], &mut [i32]) = split_at_mut(&mut a, 2);
    x.len() * 10 + y.len()
}

fn quicksort(p: *mut i32, n: usize) {
    if n < 2 {
        return;
    }
    unsafe {
        let last: *mut i32 = p.add(n - 1);
        let mut small: usize = 0;
        for i in 0..n - 1 {
            if *p.add(i) < *last {
                ptr::swap(p.add(i), p.add(small));
                small += 1;
            }
        }
        ptr::swap(p.add(small), last);
        quicksort(p, small);
        quicksort(p.add(small + 1), n - small - 1);
    }
}

pub fn case_quicksort() -> [i32; 7] {
    let mut a: [i32; 7] = [3, 7, 1, 6, 2, 5, 4];
    quicksort(a.as_mut_ptr(), 7);
    a
}
