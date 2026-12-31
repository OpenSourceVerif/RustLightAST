// S. a vector that keeps a few elements without a block of their own: with an enum

use std::mem::MaybeUninit;
use std::ptr;
use std::rc::Rc;

const INLINE: usize = 3;

enum Few<T> {
    Here {
        len: usize,
        items: [MaybeUninit<T>; INLINE],
    },
    There(Vec<T>),
}

impl<T> Few<T> {
    fn new() -> Few<T> {
        Few::Here {
            len: 0,
            items: [
                MaybeUninit::uninit(),
                MaybeUninit::uninit(),
                MaybeUninit::uninit(),
            ],
        }
    }

    fn push(&mut self, x: T) {
        match self {
            Few::There(v) => v.push(x),
            Few::Here { len, items } => {
                if *len < INLINE {
                    items[*len].write(x);
                    *len += 1;
                } else {
                    let mut v: Vec<T> = Vec::with_capacity(2 * INLINE);
                    for i in 0..INLINE {
                        v.push(unsafe { items[i].as_ptr().read() });
                    }
                    v.push(x);
                    *len = 0;
                    *self = Few::There(v);
                }
            }
        }
    }

    fn slice(&self) -> &[T] {
        match self {
            Few::There(v) => &v[..],
            Few::Here { len, items } => unsafe {
                std::slice::from_raw_parts(items.as_ptr() as *const T, *len)
            },
        }
    }
}

impl<T> Drop for Few<T> {
    fn drop(&mut self) {
        if let Few::Here { len, items } = self {
            for i in 0..*len {
                unsafe {
                    ptr::drop_in_place(items[i].as_mut_ptr());
                }
            }
        }
    }
}

pub fn case_owners() -> i32 {
    let mut v: Few<Box<i32>> = Few::new();
    v.push(Box::new(1));
    v.push(Box::new(2));
    let a: i32 = v.slice().len() as i32 * 10 + *v.slice()[1];
    for i in 3..7 {
        v.push(Box::new(i));
    }
    a * 100 + v.slice().len() as i32 * 10 + *v.slice()[5]
}

pub fn case_drops_its_elements() -> [usize; 3] {
    let r: Rc<i32> = Rc::new(1);
    let mut few: Few<Rc<i32>> = Few::new();
    let mut many: Few<Rc<i32>> = Few::new();
    few.push(Rc::clone(&r));
    few.push(Rc::clone(&r));
    for _ in 0..5 {
        many.push(Rc::clone(&r));
    }
    let all: usize = Rc::strong_count(&r);
    drop(many);
    let rest: usize = Rc::strong_count(&r);
    drop(few);
    [all, rest, Rc::strong_count(&r)]
}
