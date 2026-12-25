// E. alloc and dealloc

use std::alloc::{Layout, alloc, dealloc};

struct Stack {
    start: *mut i32,
    len: usize,
    capacity: usize,
}

fn new() -> Stack {
    Stack {
        start: unsafe { alloc(Layout::array::<i32>(1).unwrap()) as *mut i32 },
        len: 0,
        capacity: 1,
    }
}

fn push(s: &mut Stack, x: i32) {
    unsafe {
        if s.len == s.capacity {
            let old: Layout = Layout::array::<i32>(s.capacity).unwrap();
            let start: *mut i32 = alloc(Layout::array::<i32>(2 * s.capacity).unwrap()) as *mut i32;
            std::ptr::copy_nonoverlapping(s.start, start, s.len);
            dealloc(s.start as *mut u8, old);
            s.start = start;
            s.capacity = 2 * s.capacity;
        }
        *s.start.add(s.len) = x;
    }
    s.len += 1;
}

fn free(s: Stack) -> i32 {
    let mut n: i32 = 0;
    let mut i: usize = 0;
    unsafe {
        while i < s.len {
            n = n * 10 + *s.start.add(i);
            i += 1;
        }
        dealloc(
            s.start as *mut u8,
            Layout::array::<i32>(s.capacity).unwrap(),
        );
    }
    n
}

pub fn case_one_value() -> i32 {
    unsafe {
        let l: Layout = Layout::new::<i32>();
        let p: *mut i32 = alloc(l) as *mut i32;
        *p = 5;
        let x: i32 = *p;
        dealloc(p as *mut u8, l);
        x
    }
}

pub fn case_array() -> i32 {
    unsafe {
        let l: Layout = Layout::array::<i32>(3).unwrap();
        let p: *mut i32 = alloc(l) as *mut i32;
        *p = 1;
        *p.add(2) = 3;
        *p.add(1) = 2;
        let n: i32 = *p * 100 + *p.add(1) * 10 + *p.add(2);
        dealloc(p as *mut u8, l);
        n
    }
}

pub fn case_growing_stack() -> i32 {
    let mut s: Stack = new();
    push(&mut s, 1);
    push(&mut s, 2);
    push(&mut s, 3);
    push(&mut s, 4);
    push(&mut s, 5);
    free(s)
}

// A box is a block with the layout of its type.
pub fn case_box_from_alloc() -> i32 {
    unsafe {
        let p: *mut i32 = alloc(Layout::new::<i32>()) as *mut i32;
        p.write(5);
        let b: Box<i32> = Box::from_raw(p);
        *b
    }
}
