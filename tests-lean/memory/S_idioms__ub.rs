// S. programs that look right, with mistakes that are often made

use std::cell::UnsafeCell;

struct Item {
    value: i32,
    next: Option<Box<Item>>,
}

// A queue whose elements belong to boxes, with a pointer to the last one
struct Queue {
    head: Option<Box<Item>>,
    tail: *mut Item,
}

impl Queue {
    fn push(&mut self, value: i32) {
        let item: Box<Item> = Box::new(Item {
            value: value,
            next: None,
        });
        let place: &mut Option<Box<Item>> = if self.tail.is_null() {
            &mut self.head
        } else {
            unsafe { &mut (*self.tail).next }
        };
        *place = Some(item);
        self.tail = &raw mut **place.as_mut().unwrap();
    }

    fn pop(&mut self) -> i32 {
        let item: Box<Item> = self.head.take().unwrap();
        self.head = item.next;
        item.value
    }
}

// The box is moved by `pop`, and the pointer to the last element was made before.
// expect: ub alias
pub fn case_tail_of_a_queue_of_boxes() -> i32 {
    let mut q: Queue = Queue {
        head: None,
        tail: std::ptr::null_mut(),
    };
    q.push(1);
    q.push(2);
    let a: i32 = q.pop();
    q.push(3);
    a * 10 + q.pop()
}

struct MyCell<T> {
    value: UnsafeCell<T>,
}

impl<T> MyCell<T> {
    fn get_ref(&self) -> &T {
        unsafe { &*self.value.get() }
    }

    fn set(&self, x: T) {
        unsafe {
            *self.value.get() = x;
        }
    }
}

// The reason why Cell gives no references to its value.
// expect: ub dangling
pub fn case_cell_that_gives_references() -> i32 {
    let c: MyCell<Box<i32>> = MyCell {
        value: UnsafeCell::new(Box::new(1)),
    };
    let r: &i32 = &**c.get_ref();
    c.set(Box::new(2));
    *r
}

fn split<T>(s: &mut [T], mid: usize) -> (&mut [T], &mut [T]) {
    let n: usize = s.len();
    let p: *mut T = s.as_mut_ptr();
    unsafe {
        (
            std::slice::from_raw_parts_mut(p, mid),
            std::slice::from_raw_parts_mut(p.add(mid), n),
        )
    }
}

// The length of the second part does not count from `mid`.
// expect: ub bounds
pub fn case_split_with_a_wrong_length() -> usize {
    let mut a: [i32; 4] = [1, 2, 3, 4];
    let (_x, y): (&mut [i32], &mut [i32]) = split(&mut a, 1);
    y.len()
}

struct Stack {
    items: Vec<i32>,
    top: *const i32,
}

// The Vec moves its elements when it grows.
// expect: ub dangling
pub fn case_pointer_into_a_growing_vec() -> i32 {
    let mut s: Stack = Stack {
        items: Vec::with_capacity(1),
        top: std::ptr::null(),
    };
    s.items.push(5);
    s.top = &raw const s.items[0];
    for i in 0..8 {
        s.items.push(i);
    }
    unsafe { *s.top }
}

struct SelfReference {
    value: i32,
    own: *const i32,
}

fn new_self_reference(value: i32) -> SelfReference {
    let mut s: SelfReference = SelfReference {
        value: value,
        own: std::ptr::null(),
    };
    s.own = &raw const s.value;
    s
}

// The pointer leads to the variable of the function, not to the place it was moved to.
// expect: ub dangling
pub fn case_moved_with_a_pointer_to_itself() -> i32 {
    let b: Box<SelfReference> = Box::new(new_self_reference(5));
    unsafe { *b.own + b.value }
}

struct Handle {
    p: *mut i32,
}

impl Drop for Handle {
    fn drop(&mut self) {
        unsafe {
            drop(Box::from_raw(self.p));
        }
    }
}

// Two owners after the copy, and both free the memory.
// expect: ub dangling
pub fn case_owner_copied_bit_by_bit() {
    let a: Handle = Handle {
        p: Box::into_raw(Box::new(5)),
    };
    let _b: Handle = unsafe { std::ptr::read(&a) };
}

// The assignment drops the old value, which the function f got already.
// expect: ub free
pub fn case_replace_with_a_function() -> i32 {
    fn update<T, F: FnOnce(T) -> T>(place: &mut T, f: F) {
        unsafe {
            let old: T = std::ptr::read(place);
            *place = f(old);
        }
    }
    let mut b: Box<i32> = Box::new(5);
    update(&mut b, |x| Box::new(*x + 1));
    *b
}

// The string is not freed by the pointer, but by the end of the statement.
// expect: ub dangling
pub fn case_pointer_to_a_temporary() -> u8 {
    let p: *const u8 = String::from("abc").as_bytes().as_ptr();
    unsafe { *p }
}

// expect: ub alias
pub fn case_two_elements_the_wrong_way() -> i32 {
    fn two_bad(xs: &mut [i32]) -> (&mut i32, &mut i32) {
        let q: *mut [i32] = xs;
        unsafe { let a: &mut i32 = &mut (&mut *q)[0]; let b: &mut i32 = &mut (&mut *q)[1]; let c: &mut [i32] = &mut *q; c[0] = 4; (a, b) }
    }
    let mut a: [i32; 2] = [1, 2];
    let (x, y) = two_bad(&mut a);
    *x += 1;
    *x + *y
}
