// S. a vector that keeps a few elements without a block of their own: with a union

use std::alloc::{Layout, alloc, dealloc};
use std::mem::MaybeUninit;
use std::ptr;

const INLINE: usize = 3;

// The elements, or the block where they are
union Data<T: Copy> {
    here: [MaybeUninit<T>; INLINE],
    block: *mut T,
}

struct SmallVec<T: Copy> {
    data: Data<T>,
    len: usize,
    capacity: usize,
}

impl<T: Copy> SmallVec<T> {
    fn new() -> SmallVec<T> {
        SmallVec {
            data: Data {
                here: [MaybeUninit::uninit(); INLINE],
            },
            len: 0,
            capacity: INLINE,
        }
    }

    fn start(&mut self) -> *mut T {
        if self.capacity == INLINE {
            &raw mut self.data.here as *mut T
        } else {
            unsafe { self.data.block }
        }
    }

    fn push(&mut self, x: T) {
        if self.len == self.capacity {
            self.grow();
        }
        let n: usize = self.len;
        unsafe {
            self.start().add(n).write(x);
        }
        self.len += 1;
    }

    fn grow(&mut self) {
        unsafe {
            let new: *mut T = alloc(Layout::array::<T>(2 * self.capacity).unwrap()) as *mut T;
            let old: *mut T = self.start();
            ptr::copy_nonoverlapping(old, new, self.len);
            self.free();
            self.data.block = new;
            self.capacity *= 2;
        }
    }

    fn free(&mut self) {
        if self.capacity != INLINE {
            unsafe {
                dealloc(
                    self.data.block as *mut u8,
                    Layout::array::<T>(self.capacity).unwrap(),
                );
            }
        }
    }

    fn get(&mut self, i: usize) -> T {
        if i >= self.len {
            panic!("no such element");
        }
        unsafe { self.start().add(i).read() }
    }
}

impl<T: Copy> Drop for SmallVec<T> {
    fn drop(&mut self) {
        self.free();
    }
}

pub fn case_inline() -> u16 {
    let mut v: SmallVec<u16> = SmallVec::new();
    v.push(1);
    v.push(2);
    let mut w: SmallVec<u16> = v;
    w.push(3);
    w.get(0) * 100 + w.get(1) * 10 + w.get(2)
}

pub fn case_on_the_heap() -> u64 {
    let mut v: SmallVec<(u8, u64)> = SmallVec::new();
    for i in 0..10 {
        v.push((i, 10 * i as u64));
    }
    v.get(2).1 + v.get(9).1 + v.get(3).0 as u64 + v.capacity as u64 * 1000
}

pub fn case_no_such_element() -> u16 {
    let mut v: SmallVec<u16> = SmallVec::new();
    v.push(1);
    v.get(1)
}
