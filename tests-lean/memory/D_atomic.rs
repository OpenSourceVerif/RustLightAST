// D. Atomics, in one thread

use std::sync::atomic::{AtomicBool, AtomicI32, AtomicPtr, AtomicU8, AtomicUsize, Ordering, fence};

pub fn case_counter() -> usize {
    let a: AtomicUsize = AtomicUsize::new(3);
    a.fetch_add(4, Ordering::SeqCst) * 100 + a.load(Ordering::Relaxed)
}

static DROPS: AtomicUsize = AtomicUsize::new(0);

struct Counted(u8);

impl Drop for Counted {
    fn drop(&mut self) { DROPS.fetch_add(self.0 as usize, Ordering::Relaxed); }
}

pub fn case_counter_in_a_static() -> usize {
    DROPS.store(0, Ordering::SeqCst);
    { let _a: Counted = Counted(1); let _b: Counted = Counted(10); }
    drop(Counted(100));
    DROPS.load(Ordering::SeqCst)
}

pub fn case_operations() -> [u8; 7] {
    let a: AtomicU8 = AtomicU8::new(250);
    let mut out: [u8; 7] = [0; 7];
    out[0] = a.fetch_add(10, Ordering::AcqRel);
    out[1] = a.fetch_sub(5, Ordering::AcqRel);
    out[2] = a.fetch_and(0x0f, Ordering::AcqRel);
    out[3] = a.fetch_xor(0xff, Ordering::AcqRel);
    out[4] = a.fetch_max(3, Ordering::AcqRel);
    out[5] = a.fetch_nand(1, Ordering::AcqRel);
    out[6] = a.into_inner();
    out
}

pub fn case_compare_exchange() -> i32 {
    let a: AtomicI32 = AtomicI32::new(5);
    let x: Result<i32, i32> = a.compare_exchange(5, 6, Ordering::SeqCst, Ordering::Relaxed);
    let y: Result<i32, i32> = a.compare_exchange(5, 7, Ordering::SeqCst, Ordering::Relaxed);
    match (x, y) { (Ok(m), Err(n)) => m * 100 + n * 10 + a.load(Ordering::SeqCst), _ => 0 }
}

pub fn case_update() -> i32 {
    let a: AtomicI32 = AtomicI32::new(5);
    let x: Result<i32, i32> = a.fetch_update(Ordering::SeqCst, Ordering::SeqCst, |n| if n < 10 { Some(n * 3) } else { None });
    let y: Result<i32, i32> = a.fetch_update(Ordering::SeqCst, Ordering::SeqCst, |n| if n < 10 { Some(n * 3) } else { None });
    x.unwrap() * 100 + y.unwrap_err()
}

struct Lock { taken: AtomicBool, value: std::cell::UnsafeCell<i32> }

unsafe impl Sync for Lock {}

impl Lock {
    fn with<F: FnOnce(&mut i32)>(&self, f: F) -> bool {
        if self.taken.compare_exchange(false, true, Ordering::Acquire, Ordering::Relaxed).is_err() { return false; }
        f(unsafe { &mut *self.value.get() });
        self.taken.store(false, Ordering::Release);
        true
    }
}

static LOCK: Lock = Lock { taken: AtomicBool::new(false), value: std::cell::UnsafeCell::new(1) };

pub fn case_lock() -> i32 {
    let mut inner: bool = true;
    let outer: bool = LOCK.with(|n| { *n += 4; inner = LOCK.with(|n| *n = 0); });
    let mut out: i32 = 0;
    LOCK.with(|n| out = *n);
    out * 100 + outer as i32 * 10 + inner as i32
}

struct Node { value: i32, next: *mut Node }

struct Stack { head: AtomicPtr<Node> }

impl Stack {
    fn push(&self, value: i32) {
        let node: *mut Node = Box::into_raw(Box::new(Node { value, next: std::ptr::null_mut() }));
        loop {
            let head: *mut Node = self.head.load(Ordering::Relaxed);
            unsafe { (*node).next = head; }
            if self.head.compare_exchange_weak(head, node, Ordering::Release, Ordering::Relaxed).is_ok() { break; }
        }
    }
    fn pop(&self) -> Option<i32> {
        loop {
            let head: *mut Node = self.head.load(Ordering::Acquire);
            if head.is_null() { return None; }
            let next: *mut Node = unsafe { (*head).next };
            if self.head.compare_exchange(head, next, Ordering::Relaxed, Ordering::Relaxed).is_ok() {
                let node: Box<Node> = unsafe { Box::from_raw(head) };
                return Some(node.value);
            }
        }
    }
}

pub fn case_stack() -> i32 {
    let s: Stack = Stack { head: AtomicPtr::new(std::ptr::null_mut()) };
    s.push(1); s.push(2); s.push(3);
    let mut n: i32 = 0;
    while let Some(x) = s.pop() { n = n * 10 + x; }
    n
}

pub fn case_through_a_pointer() -> i32 {
    let mut x: i32 = 1;
    let p: *mut i32 = &raw mut x;
    let a: &AtomicI32 = unsafe { AtomicI32::from_ptr(p) };
    a.store(4, Ordering::Relaxed);
    unsafe { *a.as_ptr() += 1; }
    fence(Ordering::SeqCst);
    x
}

pub fn case_get_mut() -> i32 {
    let mut a: AtomicI32 = AtomicI32::new(1);
    *a.get_mut() += 1;
    a.into_inner() + std::mem::size_of::<AtomicI32>() as i32 * 10 + std::mem::align_of::<AtomicUsize>() as i32 * 100
}

pub fn case_wrong_order() -> i32 {
    let a: AtomicI32 = AtomicI32::new(1);
    let order: Ordering = Ordering::Release;
    a.load(order)
}
