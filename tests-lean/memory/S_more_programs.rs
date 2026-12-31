// Programs as they are written with raw pointers: a hash table, a thin text, a short string without a block, a pool, a free list, a gap buffer, ..
use std::alloc::{alloc, dealloc, realloc, handle_alloc_error, Layout};

use std::cell::{Cell, UnsafeCell};

use std::marker::PhantomData;

use std::mem::{self, ManuallyDrop, MaybeUninit};

use std::ops::{Deref, DerefMut};

use std::ptr::{self, NonNull};

use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

struct Table<V> { ctrl: NonNull<u8>, mask: usize, items: usize, marker: PhantomData<(u32, V)> }

const EMPTY: u8 = 0xff;

const DELETED: u8 = 0x80;

impl<V> Table<V> {
    fn layout(cap: usize) -> (Layout, usize) {
        let (l, o) = Layout::array::<u8>(cap).unwrap().extend(Layout::array::<(u32, V)>(cap).unwrap()).unwrap();
        (l.pad_to_align(), o)
    }
    fn with_capacity(cap: usize) -> Table<V> {
        assert!(cap.is_power_of_two());
        let (l, _) = Self::layout(cap);
        let p = unsafe { alloc(l) };
        let ctrl = match NonNull::new(p) { Some(p) => p, None => handle_alloc_error(l) };
        unsafe { ctrl.as_ptr().write_bytes(EMPTY, cap); }
        Table { ctrl, mask: cap - 1, items: 0, marker: PhantomData }
    }
    fn hash(k: u32) -> usize { (k.wrapping_mul(0x9E37_79B1) >> 7) as usize }
    unsafe fn slot(&self, i: usize) -> *mut (u32, V) {
        let (_, o) = Self::layout(self.mask + 1);
        unsafe { (self.ctrl.as_ptr().add(o) as *mut (u32, V)).add(i) }
    }
    fn find(&self, k: u32) -> Option<usize> {
        let h = Self::hash(k);
        let tag = (h & 0x7f) as u8;
        let mut i = h & self.mask;
        loop {
            let c = unsafe { *self.ctrl.as_ptr().add(i) };
            if c == EMPTY { return None; }
            if c == tag && unsafe { (*self.slot(i)).0 } == k { return Some(i); }
            i = (i + 1) & self.mask;
        }
    }
    fn get(&self, k: u32) -> Option<&V> { self.find(k).map(|i| unsafe { &(*self.slot(i)).1 }) }
    fn grow(&mut self) {
        let mut t = Table::with_capacity((self.mask + 1) * 2);
        for i in 0..=self.mask {
            unsafe {
                if *self.ctrl.as_ptr().add(i) & 0x80 == 0 {
                    let (k, v) = self.slot(i).read();
                    *self.ctrl.as_ptr().add(i) = DELETED;
                    t.insert(k, v);
                }
            }
        }
        mem::swap(self, &mut t);
    }
    fn insert(&mut self, k: u32, v: V) -> Option<V> {
        if let Some(i) = self.find(k) { return Some(mem::replace(unsafe { &mut (*self.slot(i)).1 }, v)); }
        if self.items * 4 >= (self.mask + 1) * 3 { self.grow(); }
        let h = Self::hash(k);
        let mut i = h & self.mask;
        unsafe {
            while *self.ctrl.as_ptr().add(i) & 0x80 == 0 { i = (i + 1) & self.mask; }
            self.ctrl.as_ptr().add(i).write((h & 0x7f) as u8);
            self.slot(i).write((k, v));
        }
        self.items += 1;
        None
    }
    fn remove(&mut self, k: u32) -> Option<V> {
        let i = match self.find(k) { Some(i) => i, None => return None };
        self.items -= 1;
        unsafe {
            *self.ctrl.as_ptr().add(i) = DELETED;
            Some(self.slot(i).read().1)
        }
    }
}

impl<V> Drop for Table<V> {
    fn drop(&mut self) {
        unsafe {
            for i in 0..=self.mask {
                if *self.ctrl.as_ptr().add(i) & 0x80 == 0 { ptr::drop_in_place(self.slot(i)); }
            }
            dealloc(self.ctrl.as_ptr(), Self::layout(self.mask + 1).0);
        }
    }
}

#[repr(C)] struct Header { count: Cell<usize>, len: usize, data: [u8; 0] }
struct Text { ptr: NonNull<Header> }

impl Text {
    fn layout(n: usize) -> Layout { Layout::new::<Header>().extend(Layout::array::<u8>(n).unwrap()).unwrap().0.pad_to_align() }
    fn new(s: &str) -> Text {
        unsafe {
            let p = alloc(Self::layout(s.len())) as *mut Header;
            (&raw mut (*p).count).write(Cell::new(1));
            (&raw mut (*p).len).write(s.len());
            ptr::copy_nonoverlapping(s.as_ptr(), (&raw mut (*p).data) as *mut u8, s.len());
            Text { ptr: NonNull::new_unchecked(p) }
        }
    }
    fn as_str(&self) -> &str {
        unsafe {
            let p = self.ptr.as_ptr();
            std::str::from_utf8_unchecked(std::slice::from_raw_parts((&raw const (*p).data) as *const u8, (*p).len))
        }
    }
}

impl Clone for Text {
    fn clone(&self) -> Text { unsafe { let c = &(*self.ptr.as_ptr()).count; c.set(c.get() + 1); } Text { ptr: self.ptr } }
}

impl Drop for Text {
    fn drop(&mut self) {
        unsafe {
            let p = self.ptr.as_ptr();
            let n = (*p).count.get() - 1;
            (*p).count.set(n);
            if n == 0 { let l = Self::layout((*p).len); dealloc(p as *mut u8, l); }
        }
    }
}

#[repr(C)] #[derive(Clone, Copy)] struct Long { ptr: *mut u8, len: usize, cap: usize }
#[repr(C)] #[derive(Clone, Copy)] struct Short { data: [u8; 23], len: u8 }
#[repr(C)] union Repr { long: Long, short: Short }
struct Sso { repr: Repr }

impl Sso {
    fn new(s: &str) -> Sso {
        if s.len() <= 23 {
            let mut data = [0u8; 23];
            data[..s.len()].copy_from_slice(s.as_bytes());
            Sso { repr: Repr { short: Short { data, len: s.len() as u8 } } }
        } else {
            let mut v = ManuallyDrop::new(s.as_bytes().to_vec());
            Sso { repr: Repr { long: Long { ptr: v.as_mut_ptr(), len: v.len(), cap: v.capacity() | 1 << 63 } } }
        }
    }
    fn is_long(&self) -> bool { unsafe { self.repr.short.len & 0x80 != 0 } }
    fn bytes(&self) -> &[u8] {
        unsafe {
            if self.is_long() { std::slice::from_raw_parts(self.repr.long.ptr, self.repr.long.len) }
            else { &self.repr.short.data[..self.repr.short.len as usize] }
        }
    }
}

impl Drop for Sso {
    fn drop(&mut self) {
        if self.is_long() { unsafe { let l = self.repr.long; drop(Vec::from_raw_parts(l.ptr, l.len, l.cap & !(1 << 63))); } }
    }
}

union Slot<T> { value: ManuallyDrop<T>, next: usize }

struct Pool<T> { slots: Vec<Slot<T>>, free: usize, used: Vec<bool> }

impl<T> Pool<T> {
    fn new() -> Pool<T> { Pool { slots: Vec::new(), free: usize::MAX, used: Vec::new() } }
    fn insert(&mut self, x: T) -> usize {
        let i = self.free;
        if i == usize::MAX {
            self.slots.push(Slot { value: ManuallyDrop::new(x) });
            self.used.push(true);
            return self.slots.len() - 1;
        }
        self.free = unsafe { self.slots[i].next };
        self.slots[i].value = ManuallyDrop::new(x);
        self.used[i] = true;
        i
    }
    fn remove(&mut self, i: usize) -> T {
        assert!(self.used[i]);
        self.used[i] = false;
        let x = unsafe { ManuallyDrop::take(&mut self.slots[i].value) };
        self.slots[i].next = self.free;
        self.free = i;
        x
    }
}

impl<T> Drop for Pool<T> {
    fn drop(&mut self) {
        for i in 0..self.slots.len() { if self.used[i] { unsafe { ManuallyDrop::drop(&mut self.slots[i].value); } } }
    }
}

struct Bump { block: *mut u8, layout: Layout, free: *mut FreeNode }

struct FreeNode { next: *mut FreeNode }

impl Bump {
    fn new(n: usize) -> Bump {
        let layout = Layout::from_size_align(n * 16, 16).unwrap();
        let block = unsafe { alloc(layout) };
        let mut free: *mut FreeNode = ptr::null_mut();
        for i in (0..n).rev() {
            let p = unsafe { block.add(i * 16) } as *mut FreeNode;
            unsafe { p.write(FreeNode { next: free }); }
            free = p;
        }
        Bump { block, layout, free }
    }
    fn take<T>(&mut self, x: T) -> Option<&'static mut T> {
        assert!(mem::size_of::<T>() <= 16 && mem::align_of::<T>() <= 16);
        if self.free.is_null() { return None; }
        unsafe {
            let p = self.free;
            self.free = (*p).next;
            let q = p as *mut T;
            q.write(x);
            Some(&mut *q)
        }
    }
    unsafe fn give<T>(&mut self, x: &'static mut T) {
        unsafe {
            let p = x as *mut T;
            ptr::drop_in_place(p);
            let p = p as *mut FreeNode;
            p.write(FreeNode { next: self.free });
            self.free = p;
        }
    }
}

impl Drop for Bump { fn drop(&mut self) { unsafe { dealloc(self.block, self.layout) } } }

unsafe fn find_byte(p: *const u8, n: usize, b: u8) -> Option<usize> {
    const LOW: u64 = 0x0101_0101_0101_0101;
    let pattern = LOW * b as u64;
    let mut i = 0;
    unsafe {
        while i < n && (p.add(i) as usize) % 8 != 0 { if *p.add(i) == b { return Some(i); } i += 1; }
        while i + 8 <= n {
            let w = (p.add(i) as *const u64).read() ^ pattern;
            if w.wrapping_sub(LOW) & !w & (LOW << 7) != 0 { break; }
            i += 8;
        }
        while i < n { if *p.add(i) == b { return Some(i); } i += 1; }
    }
    None
}

struct Hole<T> { src: *const T, dst: *mut T }

impl<T> Drop for Hole<T> { fn drop(&mut self) { unsafe { ptr::copy_nonoverlapping(self.src, self.dst, 1); } } }

fn sort<T, F: FnMut(&T, &T) -> bool>(v: &mut [T], mut less: F) {
    let p = v.as_mut_ptr();
    for i in 1..v.len() {
        unsafe {
            if !less(&*p.add(i), &*p.add(i - 1)) { continue; }
            let tmp = ManuallyDrop::new(p.add(i).read());
            let mut hole = Hole { src: &raw const *tmp, dst: p.add(i - 1) };
            ptr::copy_nonoverlapping(p.add(i - 1), p.add(i), 1);
            let mut j = i - 1;
            while j > 0 && less(&tmp, &*p.add(j - 1)) {
                ptr::copy_nonoverlapping(p.add(j - 1), p.add(j), 1);
                hole.dst = p.add(j - 1);
                j -= 1;
            }
        }
    }
}

struct Link { next: Cell<*const Link> }

struct Task { id: u32, link: Link, work: Cell<u32> }

unsafe fn task_of(l: *const Link) -> *const Task { unsafe { l.byte_sub(mem::offset_of!(Task, link)) as *const Task } }

struct Lock<T> { locked: AtomicBool, value: UnsafeCell<T> }

struct Guard<'a, T> { lock: &'a Lock<T> }

impl<T> Lock<T> {
    fn new(x: T) -> Lock<T> { Lock { locked: AtomicBool::new(false), value: UnsafeCell::new(x) } }
    fn try_lock(&self) -> Option<Guard<'_, T>> {
        if self.locked.swap(true, Ordering::Acquire) { None } else { Some(Guard { lock: self }) }
    }
}

impl<'a, T> Deref for Guard<'a, T> { type Target = T; fn deref(&self) -> &T { unsafe { &*self.lock.value.get() } } }

impl<'a, T> DerefMut for Guard<'a, T> { fn deref_mut(&mut self) -> &mut T { unsafe { &mut *self.lock.value.get() } } }

impl<'a, T> Drop for Guard<'a, T> { fn drop(&mut self) { self.lock.locked.store(false, Ordering::Release); } }

struct Once<T> { state: AtomicUsize, value: UnsafeCell<MaybeUninit<T>> }

impl<T> Once<T> {
    const fn new() -> Once<T> { Once { state: AtomicUsize::new(0), value: UnsafeCell::new(MaybeUninit::uninit()) } }
    fn get_or_init<F: FnOnce() -> T>(&self, f: F) -> &T {
        if self.state.load(Ordering::Acquire) != 2 {
            self.state.store(1, Ordering::Relaxed);
            unsafe { (*self.value.get()).write(f()); }
            self.state.store(2, Ordering::Release);
        }
        unsafe { (*self.value.get()).assume_init_ref() }
    }
}

impl<T> Drop for Once<T> { fn drop(&mut self) { if *self.state.get_mut() == 2 { unsafe { self.value.get_mut().assume_init_drop(); } } } }

struct Gap { ptr: *mut u8, cap: usize, start: usize, end: usize }

impl Gap {
    fn new(cap: usize) -> Gap { Gap { ptr: unsafe { alloc(Layout::array::<u8>(cap).unwrap()) }, cap, start: 0, end: cap } }
    fn grow(&mut self) {
        let new = self.cap * 2;
        unsafe {
            self.ptr = realloc(self.ptr, Layout::array::<u8>(self.cap).unwrap(), new);
            let tail = self.cap - self.end;
            ptr::copy(self.ptr.add(self.end), self.ptr.add(new - tail), tail);
            self.end = new - tail;
        }
        self.cap = new;
    }
    fn insert(&mut self, b: u8) {
        if self.start == self.end { self.grow(); }
        unsafe { *self.ptr.add(self.start) = b; }
        self.start += 1;
    }
    fn move_to(&mut self, at: usize) {
        unsafe {
            if at < self.start {
                let n = self.start - at;
                ptr::copy(self.ptr.add(at), self.ptr.add(self.end - n), n);
                self.start -= n;
                self.end -= n;
            } else {
                let n = at - self.start;
                ptr::copy(self.ptr.add(self.end), self.ptr.add(self.start), n);
                self.start += n;
                self.end += n;
            }
        }
    }
    fn number(&self) -> u32 {
        let (a, b) = unsafe { (std::slice::from_raw_parts(self.ptr, self.start), std::slice::from_raw_parts(self.ptr.add(self.end), self.cap - self.end)) };
        let mut n = 0;
        for &x in a { n = n * 10 + x as u32; }
        for &x in b { n = n * 10 + x as u32; }
        n
    }
}

impl Drop for Gap { fn drop(&mut self) { unsafe { dealloc(self.ptr, Layout::array::<u8>(self.cap).unwrap()) } } }

unsafe fn quicksort(lo: *mut i32, hi: *mut i32) {
    unsafe {
        if hi.offset_from(lo) < 2 { return; }
        let pivot = *lo.add(hi.offset_from(lo) as usize / 2);
        let (mut i, mut j) = (lo, hi.sub(1));
        loop {
            while *i < pivot { i = i.add(1); }
            while *j > pivot { j = j.sub(1); }
            if i >= j { break; }
            ptr::swap(i, j);
            i = i.add(1);
            j = j.sub(1);
        }
        quicksort(lo, i);
        quicksort(j.add(1), hi);
    }
}

pub fn case_hash_table() -> usize {
    let mut t: Table<String> = Table::with_capacity(4);
    for i in 0..20u32 {
        let mut s = String::from("x");
        for _ in 0..i { s.push('y'); }
        t.insert(i * 3, s);
    }
    let a = t.insert(6, String::from("new")).unwrap().len();
    let b = t.remove(9).unwrap().len();
    let c = t.get(9).is_none() as usize + t.get(57).unwrap().len();
    a * 10000 + b * 1000 + c * 10 + t.get(6).unwrap().len()
}

pub fn case_thin_text() -> usize {
    let a = Text::new("hello");
    let b = a.clone();
    drop(a);
    let e = Text::new("");
    b.as_str().len() * 100 + b.as_str().as_bytes()[1] as usize + e.as_str().len()
}

pub fn case_short_strings() -> usize {
    let a = Sso::new("short");
    let b = Sso::new("a string that does not fit into the value");
    let c = Sso::new("");
    a.bytes().len() * 1000 + b.bytes().len() * 10 + c.bytes().len() + b.is_long() as usize + (b.bytes()[2] == b's') as usize
}

pub fn case_pool() -> usize {
    let mut p: Pool<Box<usize>> = Pool::new();
    let (a, b, c) = (p.insert(Box::new(1)), p.insert(Box::new(2)), p.insert(Box::new(3)));
    let x = p.remove(b);
    let y = p.remove(a);
    let d = p.insert(Box::new(4));
    let e = p.insert(Box::new(5));
    *x * 10000 + *y * 1000 + d * 100 + e * 10 + c
}

pub fn case_free_list() -> u64 {
    let mut b = Bump::new(3);
    let x = b.take(5u64).unwrap();
    let y = b.take([1u32, 2, 3]).unwrap();
    let z = b.take(Box::new(7u8)).unwrap();
    let full = b.take(0u8).is_none() as u64;
    y[1] += 40;
    *x += y[1] as u64 + **z as u64;
    let r = *x;
    unsafe { b.give(z); b.give(x); }
    let w = b.take((1u8, 2u64)).unwrap();
    r * 100 + full * 10 + w.1
}

pub fn case_find_byte() -> usize {
    let mut a = [b'a'; 50];
    a[37] = b'z';
    unsafe { find_byte(a.as_ptr().add(3), 47, b'z').unwrap() * 10 + find_byte(a.as_ptr(), 30, b'z').is_none() as usize }
}

pub fn case_sort_boxes() -> u32 {
    let mut v = vec![Box::new(3u32), Box::new(1), Box::new(2), Box::new(0)];
    sort(&mut v, |a, b| **a < **b);
    *v[0] * 1000 + *v[1] * 100 + *v[2] * 10 + *v[3]
}

pub fn case_sort_panics() -> u32 {
    let mut v = vec![Box::new(3u32), Box::new(1), Box::new(2), Box::new(0)];
    let mut n = 0;
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| sort(&mut v, |a, b| { n += 1; if n == 5 { panic!("five") } **a < **b })));
    let mut s = 0;
    for b in v.iter() { s += **b + 10; }
    s * 10 + r.is_err() as u32
}

pub fn case_container_of() -> u32 {
    let t: [Task; 3] = [1, 2, 3].map(|id| Task { id, link: Link { next: Cell::new(ptr::null()) }, work: Cell::new(0) });
    let base = &raw const t as *const Task;
    let mut head: *const Link = ptr::null();
    for i in 0..3 { unsafe { let l = &raw const (*base.add(i)).link; (*l).next.set(head); head = l; } }
    let mut n = 0;
    while !head.is_null() {
        unsafe { let t = &*task_of(head); t.work.set(t.id * 2); n = n * 10 + t.work.get(); head = (*head).next.get(); }
    }
    n + t[0].work.get()
}

pub fn case_lock_and_once() -> usize {
    let l = Lock::new(vec![1u32]);
    let n = {
        let mut g = l.try_lock().unwrap();
        g.push(2);
        g.len() * 10 + l.try_lock().is_none() as usize
    };
    let o: Once<String> = Once::new();
    let a = o.get_or_init(|| String::from("abc")).len();
    let b = o.get_or_init(|| String::from("never")).len();
    n * 100 + a * 10 + b + l.try_lock().unwrap().len() * 10000
}

pub fn case_gap_buffer() -> u32 {
    let mut g = Gap::new(2);
    g.insert(1); g.insert(2); g.insert(3);
    g.move_to(1);
    g.insert(4); g.insert(5);
    g.move_to(4);
    g.insert(6);
    g.number()
}

pub fn case_quicksort() -> i32 {
    let mut a = [5, 2, 8, 1, 9, 3, 7, 3];
    let r = a.as_mut_ptr_range();
    unsafe { quicksort(r.start, r.end); }
    let mut n = 0;
    for x in a { n = n * 10 + x; }
    n
}
