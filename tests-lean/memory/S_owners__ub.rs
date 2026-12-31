// A queue of boxes with a raw pointer to its last node: the box is moved, so the pointer is not valid any more.
use std::cell::{Cell, RefCell, UnsafeCell};

use std::marker::PhantomData;

use std::mem::{self, ManuallyDrop, MaybeUninit};

use std::ptr::{self, NonNull};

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

// expect: ub alias
pub fn case_queue_of_boxes() -> u32 {
    let mut q: Queue = Queue { head: None, tail: ptr::null_mut() };
    q.push(1);
    q.push(2);
    let a: u32 = q.pop().unwrap();
    q.push(3);
    a * 100 + q.pop().unwrap() * 10 + q.pop().unwrap()
}
