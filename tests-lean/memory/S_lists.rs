// S. lists as they are written with raw pointers

use std::marker::PhantomData;
use std::ptr::{self, NonNull, null_mut};

// A list whose links are inside of the elements, which others own.
struct Entry {
    value: i32,
    prev: *mut Entry,
    next: *mut Entry,
}

struct Ring {
    head: Entry,
}

fn entry(value: i32) -> Entry {
    Entry {
        value: value,
        prev: null_mut(),
        next: null_mut(),
    }
}

unsafe fn init(head: *mut Entry) {
    unsafe {
        (*head).prev = head;
        (*head).next = head;
    }
}

unsafe fn insert_before(place: *mut Entry, e: *mut Entry) {
    unsafe {
        let prev: *mut Entry = (*place).prev;
        (*e).prev = prev;
        (*e).next = place;
        (*prev).next = e;
        (*place).prev = e;
    }
}

unsafe fn unlink(e: *mut Entry) {
    unsafe {
        (*(*e).prev).next = (*e).next;
        (*(*e).next).prev = (*e).prev;
        (*e).prev = e;
        (*e).next = e;
    }
}

unsafe fn digits(head: *mut Entry) -> i32 {
    let mut n: i32 = 0;
    unsafe {
        let mut p: *mut Entry = (*head).next;
        while p != head {
            n = n * 10 + (*p).value;
            p = (*p).next;
        }
    }
    n
}

unsafe fn digits_backwards(head: *mut Entry) -> i32 {
    let mut n: i32 = 0;
    unsafe {
        let mut p: *mut Entry = (*head).prev;
        while p != head {
            n = n * 10 + (*p).value;
            p = (*p).prev;
        }
    }
    n
}

pub fn case_intrusive_ring() -> [i32; 4] {
    let mut ring: Ring = Ring { head: entry(0) };
    let mut a: Entry = entry(1);
    let mut b: Entry = entry(2);
    let mut c: Entry = entry(3);
    let head: *mut Entry = &raw mut ring.head;
    let pb: *mut Entry = &raw mut b;
    unsafe {
        init(head);
        let empty: i32 = digits(head);
        insert_before(head, &raw mut a);
        insert_before(head, pb);
        insert_before(head, &raw mut c);
        let all: i32 = digits(head);
        unlink(pb);
        let rest: i32 = digits(head);
        insert_before((*head).next, pb);
        [empty, all, rest, digits_backwards(head)]
    }
}

struct Node<T> {
    value: T,
    prev: Option<NonNull<Node<T>>>,
    next: Option<NonNull<Node<T>>>,
}

struct List<T> {
    head: Option<NonNull<Node<T>>>,
    tail: Option<NonNull<Node<T>>>,
    len: usize,
    owned: PhantomData<Box<Node<T>>>,
}

impl<T> List<T> {
    fn new() -> List<T> {
        List {
            head: None,
            tail: None,
            len: 0,
            owned: PhantomData,
        }
    }

    fn push_back(&mut self, value: T) {
        let node: Box<Node<T>> = Box::new(Node {
            value: value,
            prev: self.tail,
            next: None,
        });
        let p: NonNull<Node<T>> = unsafe { NonNull::new_unchecked(Box::into_raw(node)) };
        match self.tail {
            Some(t) => unsafe { (*t.as_ptr()).next = Some(p) },
            None => self.head = Some(p),
        }
        self.tail = Some(p);
        self.len += 1;
    }

    fn push_front(&mut self, value: T) {
        let node: Box<Node<T>> = Box::new(Node {
            value: value,
            prev: None,
            next: self.head,
        });
        let p: NonNull<Node<T>> = unsafe { NonNull::new_unchecked(Box::into_raw(node)) };
        match self.head {
            Some(h) => unsafe { (*h.as_ptr()).prev = Some(p) },
            None => self.tail = Some(p),
        }
        self.head = Some(p);
        self.len += 1;
    }

    fn pop_front(&mut self) -> Option<T> {
        match self.head {
            None => None,
            Some(h) => {
                let node: Node<T> = unsafe { *Box::from_raw(h.as_ptr()) };
                self.head = node.next;
                match node.next {
                    Some(n) => unsafe { (*n.as_ptr()).prev = None },
                    None => self.tail = None,
                }
                self.len -= 1;
                Some(node.value)
            }
        }
    }

    fn pop_back(&mut self) -> Option<T> {
        match self.tail {
            None => None,
            Some(t) => {
                let node: Node<T> = unsafe { *Box::from_raw(t.as_ptr()) };
                self.tail = node.prev;
                match node.prev {
                    Some(p) => unsafe { (*p.as_ptr()).next = None },
                    None => self.head = None,
                }
                self.len -= 1;
                Some(node.value)
            }
        }
    }

    fn back_mut(&mut self) -> Option<&mut T> {
        match self.tail {
            Some(t) => Some(unsafe { &mut (*t.as_ptr()).value }),
            None => None,
        }
    }
}

impl<T> Drop for List<T> {
    fn drop(&mut self) {
        while let Some(x) = self.pop_front() {
            drop(x);
        }
    }
}

pub fn case_nonnull_list() -> i32 {
    let mut l: List<i32> = List::new();
    l.push_back(2);
    l.push_back(3);
    l.push_front(1);
    if let Some(x) = l.back_mut() {
        *x += 1;
    }
    let a: i32 = l.pop_front().unwrap();
    let b: i32 = l.pop_back().unwrap();
    let c: i32 = l.pop_back().unwrap();
    a * 1000 + b * 100 + c * 10 + l.pop_back().is_none() as i32
}

pub fn case_nonnull_list_of_owners() -> i32 {
    let mut l: List<Box<i32>> = List::new();
    for i in 1..5 {
        l.push_front(Box::new(i));
    }
    let a: Box<i32> = l.pop_back().unwrap();
    let b: Box<i32> = l.pop_front().unwrap();
    *a * 100 + *b * 10 + l.len as i32
}

struct Link {
    value: i32,
    next: *mut Link,
}

fn from_digits(mut n: i32) -> *mut Link {
    let mut head: *mut Link = null_mut();
    while n > 0 {
        head = Box::into_raw(Box::new(Link {
            value: n % 10,
            next: head,
        }));
        n /= 10;
    }
    head
}

fn into_digits(mut head: *mut Link) -> i32 {
    let mut n: i32 = 0;
    while !head.is_null() {
        let link: Box<Link> = unsafe { Box::from_raw(head) };
        n = n * 10 + link.value;
        head = link.next;
    }
    n
}

pub fn case_reverse_in_place() -> i32 {
    let mut p: *mut Link = from_digits(12345);
    let mut reversed: *mut Link = null_mut();
    while !p.is_null() {
        unsafe {
            let next: *mut Link = ptr::replace(&raw mut (*p).next, reversed);
            reversed = p;
            p = next;
        }
    }
    into_digits(reversed)
}

// The pointer walks over the places of the links, not over the elements, so the
// first element needs no case of its own.
pub fn case_remove_through_the_link() -> i32 {
    let mut head: *mut Link = from_digits(13523);
    let mut place: *mut *mut Link = &raw mut head;
    unsafe {
        while !(*place).is_null() {
            let p: *mut Link = *place;
            if (*p).value % 2 == 1 && (*p).value != 5 {
                *place = (*p).next;
                drop(Box::from_raw(p));
            } else {
                place = &raw mut (*p).next;
            }
        }
    }
    into_digits(head)
}

pub fn case_merge_sorted_lists() -> i32 {
    let mut a: *mut Link = from_digits(1468);
    let mut b: *mut Link = from_digits(2357);
    let mut head: *mut Link = null_mut();
    let mut tail: *mut *mut Link = &raw mut head;
    unsafe {
        while !a.is_null() && !b.is_null() {
            let from: *mut *mut Link = if (*a).value < (*b).value {
                &raw mut a
            } else {
                &raw mut b
            };
            *tail = *from;
            *from = (**from).next;
            tail = &raw mut (**tail).next;
        }
        *tail = if a.is_null() { b } else { a };
    }
    into_digits(head)
}

// A queue with a pointer to its last element. All links are raw pointers: a Box
// that is moved would make the pointer to the last element useless.
struct Queue {
    head: *mut Link,
    tail: *mut Link,
}

impl Queue {
    fn push(&mut self, value: i32) {
        let p: *mut Link = Box::into_raw(Box::new(Link {
            value: value,
            next: null_mut(),
        }));
        if self.tail.is_null() {
            self.head = p;
        } else {
            unsafe {
                (*self.tail).next = p;
            }
        }
        self.tail = p;
    }

    fn pop(&mut self) -> Option<i32> {
        if self.head.is_null() {
            return None;
        }
        let link: Box<Link> = unsafe { Box::from_raw(self.head) };
        self.head = link.next;
        if self.head.is_null() {
            self.tail = null_mut();
        }
        Some(link.value)
    }
}

impl Drop for Queue {
    fn drop(&mut self) {
        while self.pop().is_some() {}
    }
}

pub fn case_queue_with_a_tail() -> i32 {
    let mut q: Queue = Queue {
        head: null_mut(),
        tail: null_mut(),
    };
    q.push(1);
    q.push(2);
    let a: i32 = q.pop().unwrap();
    q.push(3);
    let b: i32 = q.pop().unwrap();
    let c: i32 = q.pop().unwrap();
    let none: bool = q.pop().is_none();
    q.push(4);
    q.push(5);
    a * 1000 + b * 100 + c * 10 + none as i32
}
