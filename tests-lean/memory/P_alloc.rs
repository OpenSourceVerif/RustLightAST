// P. blocks of memory with a layout

use std::alloc::{Layout, alloc, alloc_zeroed, dealloc, realloc};

#[repr(C)]
struct Point {
    x: u8,
    y: u32,
}

struct Three {
    a: u8,
    b: u32,
    c: u8,
}

// Hands out parts of one block, one after the other.
struct Bump {
    start: *mut u8,
    used: usize,
    size: usize,
}

impl Bump {
    fn new(size: usize) -> Bump {
        let start: *mut u8 = unsafe { alloc(Layout::from_size_align(size, 16).unwrap()) };
        Bump {
            start: start,
            used: 0,
            size: size,
        }
    }

    fn block(&mut self, layout: Layout) -> *mut u8 {
        let at: usize = (self.used + layout.align() - 1) & !(layout.align() - 1);
        if at + layout.size() > self.size {
            return std::ptr::null_mut();
        }
        self.used = at + layout.size();
        unsafe { self.start.add(at) }
    }

    fn put<T>(&mut self, x: T) -> *mut T {
        let p: *mut T = self.block(Layout::new::<T>()) as *mut T;
        if !p.is_null() {
            unsafe {
                p.write(x);
            }
        }
        p
    }
}

impl Drop for Bump {
    fn drop(&mut self) {
        unsafe {
            dealloc(self.start, Layout::from_size_align(self.size, 16).unwrap());
        }
    }
}

pub fn case_layout_of_types() -> [(usize, usize); 4] {
    let a: Layout = Layout::new::<u8>();
    let b: Layout = Layout::new::<Three>();
    let c: Layout = Layout::new::<Point>();
    let d: Layout = Layout::new::<()>();
    [
        (a.size(), a.align()),
        (b.size(), b.align()),
        (c.size(), c.align()),
        (d.size(), d.align()),
    ]
}

pub fn case_layout_from_numbers() -> (usize, usize) {
    let l: Layout = Layout::from_size_align(24, 8).unwrap();
    (l.size(), l.align())
}

// The size need not be a multiple of the alignment.
pub fn case_layout_with_a_rest() -> (usize, usize) {
    let l: Layout = unsafe { Layout::from_size_align_unchecked(5, 4) };
    (l.size(), l.align())
}

pub fn case_layout_not_possible() -> [bool; 3] {
    [
        Layout::from_size_align(8, 3).is_err(),
        Layout::from_size_align(8, 0).is_err(),
        Layout::from_size_align(isize::MAX as usize, 8).is_err(),
    ]
}

pub fn case_layout_of_an_array() -> [(usize, usize); 3] {
    let a: Layout = Layout::array::<u16>(5).unwrap();
    let b: Layout = Layout::array::<Three>(3).unwrap();
    let c: Layout = Layout::array::<u64>(0).unwrap();
    [
        (a.size(), a.align()),
        (b.size(), b.align()),
        (c.size(), c.align()),
    ]
}

pub fn case_array_too_large() -> bool {
    Layout::array::<u32>(usize::MAX / 2).is_err()
}

pub fn case_block_from_numbers() -> u32 {
    unsafe {
        let l: Layout = Layout::from_size_align(8, 4).unwrap();
        let p: *mut u32 = alloc(l) as *mut u32;
        *p = 1;
        *p.add(1) = 2;
        let n: u32 = *p * 10 + *p.add(1);
        dealloc(p as *mut u8, l);
        n
    }
}

pub fn case_block_is_aligned() -> [bool; 3] {
    let mut result: [bool; 3] = [false; 3];
    let aligns: [usize; 3] = [1, 16, 4096];
    for i in 0..3 {
        unsafe {
            let l: Layout = Layout::from_size_align(10, aligns[i]).unwrap();
            let p: *mut u8 = alloc(l);
            result[i] = p as usize % aligns[i] == 0;
            dealloc(p, l);
        }
    }
    result
}

pub fn case_zeroed() -> [u32; 2] {
    unsafe {
        let l: Layout = Layout::array::<u32>(2).unwrap();
        let p: *mut u32 = alloc_zeroed(l) as *mut u32;
        *p.add(1) += 5;
        let a: [u32; 2] = [*p, *p.add(1)];
        dealloc(p as *mut u8, l);
        a
    }
}

pub fn case_struct_in_a_block() -> u32 {
    unsafe {
        let l: Layout = Layout::new::<Point>();
        let p: *mut Point = alloc(l) as *mut Point;
        (*p).x = 1;
        (*p).y = 2;
        let n: u32 = (*p).x as u32 * 10 + (*p).y;
        dealloc(p as *mut u8, l);
        n
    }
}

// The block has no type: a value of one type follows one of another.
pub fn case_other_type_later() -> (u32, u16, bool) {
    unsafe {
        let l: Layout = Layout::from_size_align(4, 4).unwrap();
        let p: *mut u8 = alloc(l);
        *(p as *mut u32) = 0x04030201;
        let a: u32 = *(p as *mut u32);
        *(p as *mut u16).add(1) = 7;
        let b: u16 = *(p as *mut u16).add(1);
        *(p as *mut bool) = true;
        let c: bool = *(p as *mut bool);
        dealloc(p, l);
        (a, b, c)
    }
}

pub fn case_different_types_side_by_side() -> u64 {
    unsafe {
        let l: Layout = Layout::from_size_align(16, 8).unwrap();
        let p: *mut u8 = alloc(l);
        *(p as *mut u64) = 1;
        *(p.add(8) as *mut u32) = 2;
        *(p.add(12) as *mut u16) = 3;
        *p.add(14) = 4;
        let n: u64 = *(p as *mut u64) * 1000
            + *(p.add(8) as *mut u32) as u64 * 100
            + *(p.add(12) as *mut u16) as u64 * 10
            + *p.add(14) as u64;
        dealloc(p, l);
        n
    }
}

pub fn case_realloc_larger() -> u32 {
    unsafe {
        let l: Layout = Layout::array::<u32>(2).unwrap();
        let mut p: *mut u32 = alloc(l) as *mut u32;
        *p = 1;
        *p.add(1) = 2;
        p = realloc(p as *mut u8, l, 16) as *mut u32;
        *p.add(2) = 3;
        *p.add(3) = 4;
        let n: u32 = *p * 1000 + *p.add(1) * 100 + *p.add(2) * 10 + *p.add(3);
        dealloc(p as *mut u8, Layout::array::<u32>(4).unwrap());
        n
    }
}

pub fn case_realloc_smaller() -> u32 {
    unsafe {
        let l: Layout = Layout::array::<u32>(4).unwrap();
        let mut p: *mut u32 = alloc_zeroed(l) as *mut u32;
        *p = 5;
        p = realloc(p as *mut u8, l, 4) as *mut u32;
        let n: u32 = *p;
        dealloc(p as *mut u8, Layout::new::<u32>());
        n
    }
}

// What is not written yet may be moved to the new block.
pub fn case_realloc_uninitialised() -> u8 {
    unsafe {
        let l: Layout = Layout::array::<u8>(4).unwrap();
        let mut p: *mut u8 = alloc(l);
        *p.add(3) = 7;
        p = realloc(p, l, 8);
        let n: u8 = *p.add(3);
        dealloc(p, Layout::array::<u8>(8).unwrap());
        n
    }
}

pub fn case_box_with_the_same_layout() -> u32 {
    unsafe {
        let p: *mut Point = alloc_zeroed(Layout::from_size_align(8, 4).unwrap()) as *mut Point;
        (*p).y = 5;
        let b: Box<Point> = Box::from_raw(p);
        b.x as u32 + b.y
    }
}

pub fn case_box_freed_by_hand() -> i32 {
    let p: *mut i32 = Box::into_raw(Box::new(5));
    unsafe {
        let x: i32 = *p;
        dealloc(p as *mut u8, Layout::new::<i32>());
        x
    }
}

pub fn case_different_blocks() -> bool {
    unsafe {
        let l: Layout = Layout::new::<u64>();
        let p: *mut u8 = alloc(l);
        let q: *mut u8 = alloc(l);
        let same: bool = p == q;
        dealloc(q, l);
        dealloc(p, l);
        same
    }
}

pub fn case_bump_values() -> u64 {
    let mut b: Bump = Bump::new(64);
    let p: *mut u8 = b.put(1);
    let q: *mut u64 = b.put(2);
    let r: *mut u16 = b.put(3);
    let s: *mut u32 = b.put(4);
    unsafe {
        *p += 1;
        *q += 1;
        *p as u64 * 1000 + *q * 100 + *r as u64 * 10 + *s as u64
    }
}

pub fn case_bump_offsets() -> [usize; 4] {
    let mut b: Bump = Bump::new(64);
    let start: usize = b.start as usize;
    let p: *mut u8 = b.put(1);
    let q: *mut u64 = b.put(2);
    let r: *mut u16 = b.put(3);
    let s: *mut u32 = b.put(4);
    [
        p as usize - start,
        q as usize - start,
        r as usize - start,
        s as usize - start,
    ]
}

pub fn case_bump_full() -> [bool; 3] {
    let mut b: Bump = Bump::new(12);
    let p: *mut u64 = b.put(1);
    let q: *mut u64 = b.put(2);
    let r: *mut u32 = b.put(3);
    [p.is_null(), q.is_null(), r.is_null()]
}
