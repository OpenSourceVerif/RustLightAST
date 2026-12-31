// S. small pieces of unsafe code as they are found in libraries

use std::marker::PhantomData;
use std::mem::MaybeUninit;
use std::ptr;
use std::rc::Rc;

// A pointer whose lowest bit says something about its target
struct Tagged<T> {
    p: *mut T,
    owned: PhantomData<Box<T>>,
}

impl<T> Tagged<T> {
    fn new(x: Box<T>, mark: bool) -> Tagged<T> {
        let p: *mut T = Box::into_raw(x);
        Tagged {
            p: p.map_addr(|n| n | mark as usize),
            owned: PhantomData,
        }
    }

    fn pointer(&self) -> *mut T {
        self.p.map_addr(|n| n & !1)
    }

    fn mark(&self) -> bool {
        self.p.addr() & 1 == 1
    }

    fn set_mark(&mut self, mark: bool) {
        self.p = self.pointer().map_addr(|n| n | mark as usize);
    }

    fn get(&self) -> &T {
        unsafe { &*self.pointer() }
    }
}

impl<T> Drop for Tagged<T> {
    fn drop(&mut self) {
        unsafe {
            drop(Box::from_raw(self.pointer()));
        }
    }
}

pub fn case_tagged_pointer() -> (u32, bool, bool) {
    let mut t: Tagged<u32> = Tagged::new(Box::new(5), true);
    let before: bool = t.mark();
    t.set_mark(false);
    (*t.get(), before, t.mark())
}

pub fn case_tagged_pointer_owns() -> usize {
    let r: Rc<i32> = Rc::new(1);
    let t: Tagged<Rc<i32>> = Tagged::new(Box::new(Rc::clone(&r)), true);
    let n: usize = Rc::strong_count(t.get());
    drop(t);
    n * 10 + Rc::strong_count(&r)
}

// Small numbers are kept in the pointer itself.
#[derive(Clone, Copy)]
struct Value(*mut i64);

impl Value {
    fn new(n: i64) -> Value {
        if n >= 0 && n < 1000 {
            Value(ptr::without_provenance_mut((n as usize) << 1 | 1))
        } else {
            Value(Box::into_raw(Box::new(n)))
        }
    }

    fn get(self) -> i64 {
        if self.0.addr() & 1 == 1 {
            (self.0.addr() >> 1) as i64
        } else {
            unsafe { *self.0 }
        }
    }

    fn free(self) {
        if self.0.addr() & 1 == 0 {
            unsafe {
                drop(Box::from_raw(self.0));
            }
        }
    }
}

pub fn case_number_or_pointer() -> i64 {
    let a: Value = Value::new(7);
    let b: Value = Value::new(-5000);
    let n: i64 = a.get() + b.get();
    a.free();
    b.free();
    n
}

struct Pair {
    a: Box<i32>,
    b: Box<i32>,
    n: i32,
}

pub fn case_swap_two_fields() -> i32 {
    let mut p: Pair = Pair {
        a: Box::new(1),
        b: Box::new(2),
        n: 3,
    };
    let q: *mut Pair = &raw mut p;
    unsafe {
        ptr::swap(&raw mut (*q).a, &raw mut (*q).b);
    }
    *p.a * 100 + *p.b * 10 + p.n
}

fn swap<T>(a: &mut T, b: &mut T) {
    let mut t: MaybeUninit<T> = MaybeUninit::uninit();
    unsafe {
        ptr::copy_nonoverlapping(a, t.as_mut_ptr(), 1);
        ptr::copy_nonoverlapping(b, a, 1);
        ptr::copy_nonoverlapping(t.as_ptr(), b, 1);
    }
}

pub fn case_swap_by_copies() -> i32 {
    let mut a: Vec<i32> = vec![1, 2];
    let mut b: Vec<i32> = vec![3];
    swap(&mut a, &mut b);
    a[0] * 10 + b.len() as i32
}

fn take<T>(o: &mut Option<T>) -> Option<T> {
    unsafe {
        let old: Option<T> = ptr::read(o);
        ptr::write(o, None);
        old
    }
}

pub fn case_take_with_read_and_write() -> i32 {
    let mut o: Option<Box<i32>> = Some(Box::new(5));
    let a: Option<Box<i32>> = take(&mut o);
    let b: Option<Box<i32>> = take(&mut o);
    *a.unwrap() * 10 + b.is_none() as i32
}

// No old value is dropped, and no new one when f panics.
fn update<T, F: FnOnce(T) -> T>(place: &mut T, f: F) {
    unsafe {
        let old: T = ptr::read(place);
        let new: T = f(old);
        ptr::write(place, new);
    }
}

pub fn case_update_an_owner() -> i32 {
    let mut b: Box<i32> = Box::new(5);
    update(&mut b, |x| Box::new(*x * 2));
    *b
}

pub fn case_array_element_by_element() -> i32 {
    let mut a: [MaybeUninit<Box<i32>>; 3] = [
        MaybeUninit::uninit(),
        MaybeUninit::uninit(),
        MaybeUninit::uninit(),
    ];
    for i in 0..3 {
        a[2 - i].write(Box::new(i as i32));
    }
    let b: [Box<i32>; 3] = unsafe { std::mem::transmute(a) };
    *b[0] * 100 + *b[1] * 10 + *b[2]
}

static mut COUNTER: u32 = 0;
static mut TABLE: [u32; 4] = [0; 4];

fn next_id() -> u32 {
    unsafe {
        COUNTER += 1;
        COUNTER
    }
}

pub fn case_counter() -> u32 {
    let first: u32 = next_id();
    next_id();
    next_id() - first
}

fn record(i: usize, n: u32) {
    let table: *mut [u32; 4] = &raw mut TABLE;
    unsafe {
        (*table)[i] += n;
    }
}

pub fn case_table() -> u32 {
    let p: *mut u32 = &raw mut TABLE as *mut u32;
    unsafe {
        ptr::write_bytes(p, 0, 4);
        record(1, 5);
        record(3, 7);
        record(1, 1);
        *p * 100 + *p.add(1) * 10 + TABLE[3]
    }
}

// All bit patterns are values of the type, and it has no padding.
unsafe trait Plain: Copy {}

unsafe impl Plain for u8 {}
unsafe impl Plain for u32 {}
unsafe impl Plain for i64 {}
unsafe impl<T: Plain> Plain for [T; 2] {}

fn bytes<T: Plain>(x: &T) -> &[u8] {
    unsafe { std::slice::from_raw_parts(x as *const T as *const u8, size_of::<T>()) }
}

fn from_bytes<T: Plain>(b: &[u8]) -> Option<T> {
    if b.len() < size_of::<T>() {
        None
    } else {
        Some(unsafe { (b.as_ptr() as *const T).read_unaligned() })
    }
}

pub fn case_unsafe_trait() -> (usize, u8, u32, bool) {
    let a: [u32; 2] = [1, 0x01020304];
    let b: &[u8] = bytes(&a);
    let n: u32 = from_bytes(&b[4..]).unwrap();
    let too_long: Option<i64> = from_bytes(&b[1..]);
    (b.len(), b[4], n, too_long.is_none())
}

unsafe trait Zeroable {
    fn zero() -> Self;
}

unsafe impl Zeroable for u32 {
    fn zero() -> Self {
        0
    }
}

unsafe impl<T> Zeroable for Option<Box<T>> {
    fn zero() -> Self {
        unsafe { std::mem::zeroed() }
    }
}

pub fn case_unsafe_trait_with_a_function() -> (u32, bool) {
    let n: u32 = Zeroable::zero();
    let o: Option<Box<i32>> = Zeroable::zero();
    (n, o.is_none())
}

// Runs its closure at the end of the scope, unless it is forgotten.
struct Guard<'a> {
    f: &'a dyn Fn(),
}

impl Drop for Guard<'_> {
    fn drop(&mut self) {
        (self.f)();
    }
}

pub fn case_guard() -> i32 {
    let n: std::cell::Cell<i32> = std::cell::Cell::new(1);
    let f = || n.set(n.get() * 10);
    {
        let _g: Guard = Guard { f: &f };
        n.set(n.get() + 1);
    }
    let h: Guard = Guard { f: &f };
    std::mem::forget(h);
    n.get()
}
