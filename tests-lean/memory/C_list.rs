// C. lists and trees with raw pointers

use std::ptr::null_mut;

struct Node {
    value: i32,
    next: *mut Node,
}

struct Tree {
    value: i32,
    left: *mut Tree,
    right: *mut Tree,
}

struct Double {
    value: i32,
    prev: *mut Double,
    next: *mut Double,
}

fn push(head: *mut Node, value: i32) -> *mut Node {
    Box::into_raw(Box::new(Node {
        value: value,
        next: head,
    }))
}

// Reads the list, and frees it.
fn digits(head: *mut Node) -> i32 {
    let mut p: *mut Node = head;
    let mut n: i32 = 0;
    while !p.is_null() {
        let node: Box<Node> = unsafe { Box::from_raw(p) };
        n = n * 10 + node.value;
        p = node.next;
    }
    n
}

fn insert(t: *mut Tree, value: i32) -> *mut Tree {
    if t.is_null() {
        return Box::into_raw(Box::new(Tree {
            value: value,
            left: null_mut(),
            right: null_mut(),
        }));
    }
    unsafe {
        if value < (*t).value {
            (*t).left = insert((*t).left, value);
        } else {
            (*t).right = insert((*t).right, value);
        }
    }
    t
}

// The values in order after the digits of n; the tree is freed.
fn in_order(t: *mut Tree, n: i32) -> i32 {
    if t.is_null() {
        return n;
    }
    let b: Box<Tree> = unsafe { Box::from_raw(t) };
    in_order(b.right, in_order(b.left, n) * 10 + b.value)
}

fn double(value: i32) -> *mut Double {
    Box::into_raw(Box::new(Double {
        value: value,
        prev: null_mut(),
        next: null_mut(),
    }))
}

pub fn case_list() -> i32 {
    let l: *mut Node = push(push(push(null_mut(), 1), 2), 3);
    digits(l)
}

pub fn case_tree() -> i32 {
    let mut t: *mut Tree = insert(null_mut(), 3);
    t = insert(t, 1);
    t = insert(t, 4);
    t = insert(t, 2);
    in_order(t, 0)
}

// The middle one of three takes itself out.
pub fn case_doubly_linked() -> i32 {
    let a: *mut Double = double(1);
    let b: *mut Double = double(2);
    let c: *mut Double = double(3);
    unsafe {
        (*a).next = b;
        (*b).prev = a;
        (*b).next = c;
        (*c).prev = b;
        (*(*b).prev).next = (*b).next;
        (*(*b).next).prev = (*b).prev;
        drop(Box::from_raw(b));
        let n: i32 = (*(*a).next).value * 10 + (*(*c).prev).value;
        drop(Box::from_raw(a));
        drop(Box::from_raw(c));
        n
    }
}
