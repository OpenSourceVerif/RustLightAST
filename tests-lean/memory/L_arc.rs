// L. `std::sync::Arc` and its `Weak`, in one thread

use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Weak};

pub fn case_counts() -> i32 {
    let a = Arc::new(5);
    let b = Arc::clone(&a);
    let w: Weak<i32> = Arc::downgrade(&a);
    let n = Arc::strong_count(&a) * 100 + Arc::weak_count(&b) * 1000;
    let some = w.upgrade().is_some();
    drop((a, b));
    n as i32 + some as i32 * 10 + w.upgrade().is_none() as i32
}

pub fn case_only_owner() -> i32 {
    let a: Arc<[i32]> = Arc::from(vec![1, 2]);
    let mut b: Arc<i32> = 3.into();
    *Arc::make_mut(&mut b) = 5;
    *Arc::get_mut(&mut b).unwrap() += 1;
    a[1] * 10 + Arc::try_unwrap(b).unwrap()
}

struct Node {
    value: i32,
    next: Option<Arc<Node>>,
}

impl Node {
    fn shared(self: &Arc<Self>) -> Arc<Node> {
        self.clone()
    }
    fn value(self: Arc<Self>) -> i32 {
        self.value
    }
}

pub fn case_receivers() -> i32 {
    let a = Arc::new(Node { value: 1, next: None });
    let b = Arc::new(Node { value: 2, next: Some(a.shared()) });
    let next = b.next.as_ref().unwrap();
    next.value + b.clone().value() * 10 + Arc::ptr_eq(&a, next) as i32 * 100
}

pub fn case_callable() -> i32 {
    let f: Arc<dyn Fn(i32) -> i32> = Arc::new(|x| x + 1);
    let g = f.clone();
    f(1) * 10 + g(2)
}

pub fn case_counter() -> usize {
    let a = Arc::new(AtomicUsize::new(0));
    let b = a.clone();
    b.fetch_add(3, Ordering::SeqCst);
    a.load(Ordering::SeqCst)
}

pub fn case_raw() -> i32 {
    let a = std::sync::Arc::new(4);
    let p = Arc::into_raw(a);
    let r = unsafe { std::sync::Arc::from_raw(p) };
    *r
}

type Shared = Arc<i32>;

pub fn case_alias() -> i32 {
    let a: Shared = Arc::new(4);
    let w = Weak::new();
    let b: Option<Shared> = w.upgrade();
    *a * 10 + b.is_none() as i32
}

mod names {
    pub mod by_glob {
        use std::sync::*;
        pub fn f() -> i32 {
            let a: Arc<i32> = Arc::new(3);
            *a
        }
    }
    pub mod by_module {
        use std::sync;
        pub fn f() -> i32 {
            let a: sync::Arc<i32> = sync::Arc::new(4);
            *a
        }
    }
}

pub fn case_names() -> i32 {
    names::by_glob::f() * 10 + names::by_module::f()
}

pub fn case_without_a_value() -> i32 {
    let mut r = Arc::<i32>::new_uninit();
    Arc::get_mut(&mut r).unwrap().write(5);
    let r = unsafe { r.assume_init() };
    *r
}

trait Next {
    fn next_number(&self) -> i32;
}

impl Next for Arc<i32> {
    fn next_number(&self) -> i32 {
        **self + 1
    }
}

pub fn case_trait() -> i32 {
    Arc::new(3).next_number()
}
