use std::alloc::{self, Layout};
use std::cell::UnsafeCell;
use std::marker::PhantomData;
use std::mem::{self, ManuallyDrop, MaybeUninit};
use std::ops::{Deref, DerefMut};
use std::ptr::{self, NonNull};

// XOR linked list
struct XNode { value: i32, link: usize }

struct XorList { head: *mut XNode, tail: *mut XNode }

impl XorList {
    fn new() -> XorList { XorList { head: ptr::null_mut(), tail: ptr::null_mut() } }
    fn push(&mut self, value: i32) {
        let node: *mut XNode = Box::into_raw(Box::new(XNode { value, link: self.tail.expose_provenance() }));
        if self.tail.is_null() { self.head = node; }
        else { unsafe { (*self.tail).link ^= node.expose_provenance(); } }
        self.tail = node;
    }
    fn sum_forward(&self) -> i32 {
        let mut prev: usize = 0;
        let mut cur: *mut XNode = self.head;
        let mut n: i32 = 0;
        while !cur.is_null() {
            unsafe {
                n = n * 10 + (*cur).value;
                let next: usize = (*cur).link ^ prev;
                prev = cur.expose_provenance();
                cur = ptr::with_exposed_provenance_mut(next);
            }
        }
        n
    }
}

impl Drop for XorList {
    fn drop(&mut self) {
        let mut prev: usize = 0;
        let mut cur: *mut XNode = self.head;
        while !cur.is_null() {
            unsafe {
                let node: Box<XNode> = Box::from_raw(cur);
                let next: usize = node.link ^ prev;
                prev = cur.expose_provenance();
                cur = ptr::with_exposed_provenance_mut(next);
            }
        }
    }
}

pub fn case_xor_list() -> i32 {
    let mut l: XorList = XorList::new();
    l.push(1); l.push(2); l.push(3);
    l.sum_forward()
}

// Ring buffer
struct Ring<T> { buf: *mut T, cap: usize, head: usize, len: usize }

impl<T> Ring<T> {
    fn with_capacity(cap: usize) -> Ring<T> {
        let buf: *mut T = unsafe { alloc::alloc(Layout::array::<T>(cap).unwrap()) as *mut T };
        Ring { buf, cap, head: 0, len: 0 }
    }
    fn push_back(&mut self, x: T) -> Result<(), T> {
        if self.len == self.cap { return Err(x); }
        unsafe { self.buf.add((self.head + self.len) % self.cap).write(x); }
        self.len += 1;
        Ok(())
    }
    fn pop_front(&mut self) -> Option<T> {
        if self.len == 0 { return None; }
        let x: T = unsafe { self.buf.add(self.head).read() };
        self.head = (self.head + 1) % self.cap;
        self.len -= 1;
        Some(x)
    }
}

impl<T> Drop for Ring<T> {
    fn drop(&mut self) {
        while let Some(_) = self.pop_front() {}
        unsafe { alloc::dealloc(self.buf as *mut u8, Layout::array::<T>(self.cap).unwrap()); }
    }
}

pub fn case_ring() -> i32 {
    let mut r: Ring<Box<i32>> = Ring::with_capacity(3);
    let mut n: i32 = 0;
    let mut i: i32 = 0;
    while i < 10 {
        if let Err(b) = r.push_back(Box::new(i)) {
            n += *r.pop_front().unwrap();
            let _ = r.push_back(b);
        }
        i += 1;
    }
    n * 10 + r.len as i32
}

// A Cell and a RefCell of one's own
struct MyCell<T> { value: UnsafeCell<T> }

impl<T: Copy> MyCell<T> {
    fn new(value: T) -> MyCell<T> { MyCell { value: UnsafeCell::new(value) } }
    fn get(&self) -> T { unsafe { *self.value.get() } }
    fn set(&self, x: T) { unsafe { *self.value.get() = x; } }
}

struct MyRefCell<T> { state: MyCell<isize>, value: UnsafeCell<T> }

struct MyRefMut<'a, T> { cell: &'a MyRefCell<T> }

impl<T> MyRefCell<T> {
    fn new(value: T) -> MyRefCell<T> { MyRefCell { state: MyCell::new(0), value: UnsafeCell::new(value) } }
    fn try_borrow_mut(&self) -> Option<MyRefMut<'_, T>> {
        if self.state.get() != 0 { return None; }
        self.state.set(-1);
        Some(MyRefMut { cell: self })
    }
}

impl<'a, T> Deref for MyRefMut<'a, T> {
    type Target = T;
    fn deref(&self) -> &T { unsafe { &*self.cell.value.get() } }
}

impl<'a, T> DerefMut for MyRefMut<'a, T> {
    fn deref_mut(&mut self) -> &mut T { unsafe { &mut *self.cell.value.get() } }
}

impl<'a, T> Drop for MyRefMut<'a, T> {
    fn drop(&mut self) { self.cell.state.set(0); }
}

pub fn case_own_refcell() -> i32 {
    let c: MyRefCell<i32> = MyRefCell::new(1);
    {
        let mut a: MyRefMut<i32> = c.try_borrow_mut().unwrap();
        *a += 4;
        if c.try_borrow_mut().is_some() { return -1; }
        *a *= 2;
    }
    let b: MyRefMut<i32> = c.try_borrow_mut().unwrap();
    *b
}

// A Box of one's own
struct MyBox<T> { ptr: NonNull<T>, own: PhantomData<T> }

impl<T> MyBox<T> {
    fn new(x: T) -> MyBox<T> {
        let l: Layout = Layout::new::<T>();
        let p: *mut T = if l.size() == 0 { NonNull::dangling().as_ptr() } else { unsafe { alloc::alloc(l) as *mut T } };
        unsafe { p.write(x); }
        MyBox { ptr: NonNull::new(p).unwrap(), own: PhantomData }
    }
    fn into_inner(self) -> T {
        let this: ManuallyDrop<MyBox<T>> = ManuallyDrop::new(self);
        let x: T = unsafe { this.ptr.as_ptr().read() };
        let l: Layout = Layout::new::<T>();
        if l.size() != 0 { unsafe { alloc::dealloc(this.ptr.as_ptr() as *mut u8, l); } }
        x
    }
}

impl<T> Deref for MyBox<T> {
    type Target = T;
    fn deref(&self) -> &T { unsafe { self.ptr.as_ref() } }
}

impl<T> Drop for MyBox<T> {
    fn drop(&mut self) {
        let l: Layout = Layout::new::<T>();
        unsafe {
            ptr::drop_in_place(self.ptr.as_ptr());
            if l.size() != 0 { alloc::dealloc(self.ptr.as_ptr() as *mut u8, l); }
        }
    }
}

pub fn case_own_box() -> i32 {
    let a: MyBox<Box<i32>> = MyBox::new(Box::new(3));
    let b: MyBox<()> = MyBox::new(());
    let c: MyBox<(u8, i32)> = MyBox::new((1, 5));
    let _unit: () = *b;
    let n: i32 = **a + c.1;
    n + *a.into_inner()
}

// An array that is filled element by element, with a guard
struct Guard<T, const N: usize> { array: [MaybeUninit<T>; N], done: usize }

impl<T, const N: usize> Drop for Guard<T, N> {
    fn drop(&mut self) {
        let mut i: usize = 0;
        while i < self.done { unsafe { self.array[i].assume_init_drop(); } i += 1; }
    }
}

fn make<T, F: FnMut(usize) -> T, const N: usize>(mut f: F) -> [T; N] {
    let mut g: Guard<T, N> = Guard { array: [const { MaybeUninit::uninit() }; N], done: 0 };
    while g.done < N { g.array[g.done].write(f(g.done)); g.done += 1; }
    let out: [T; N] = unsafe { (&raw const g.array as *const [T; N]).read() };
    mem::forget(g);
    out
}

pub fn case_make_array() -> i32 {
    let a: [Box<i32>; 4] = make(|i| Box::new(i as i32 * 2));
    *a[0] + *a[1] + *a[2] + *a[3]
}
