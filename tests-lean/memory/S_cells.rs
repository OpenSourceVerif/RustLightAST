// S. own versions of Cell, RefCell and Rc

use std::cell::UnsafeCell;
use std::marker::PhantomData;
use std::ops::{Deref, DerefMut};
use std::ptr::{self, NonNull};

struct MyCell<T> {
    value: UnsafeCell<T>,
}

impl<T> MyCell<T> {
    fn new(x: T) -> MyCell<T> {
        MyCell {
            value: UnsafeCell::new(x),
        }
    }

    fn replace(&self, x: T) -> T {
        unsafe { ptr::replace(self.value.get(), x) }
    }

    fn set(&self, x: T) {
        drop(self.replace(x));
    }
}

impl<T: Copy> MyCell<T> {
    fn get(&self) -> T {
        unsafe { *self.value.get() }
    }
}

pub fn case_cell() -> i32 {
    let c: MyCell<i32> = MyCell::new(1);
    let r: &MyCell<i32> = &c;
    let s: &MyCell<i32> = &c;
    r.set(s.get() + 1);
    s.set(r.get() * 5);
    c.replace(7) * 10 + c.get()
}

pub fn case_cell_of_an_owner() -> i32 {
    let c: MyCell<Box<i32>> = MyCell::new(Box::new(1));
    c.set(Box::new(2));
    *c.replace(Box::new(3))
}

// How often the value is borrowed: -1 is a mutable borrow
struct MyRefCell<T> {
    borrows: MyCell<isize>,
    value: UnsafeCell<T>,
}

struct MyRef<'a, T> {
    cell: &'a MyRefCell<T>,
}

struct MyRefMut<'a, T> {
    cell: &'a MyRefCell<T>,
}

impl<T> MyRefCell<T> {
    fn new(x: T) -> MyRefCell<T> {
        MyRefCell {
            borrows: MyCell::new(0),
            value: UnsafeCell::new(x),
        }
    }

    fn borrow(&self) -> Option<MyRef<'_, T>> {
        if self.borrows.get() < 0 {
            return None;
        }
        self.borrows.set(self.borrows.get() + 1);
        Some(MyRef { cell: self })
    }

    fn borrow_mut(&self) -> Option<MyRefMut<'_, T>> {
        if self.borrows.get() != 0 {
            return None;
        }
        self.borrows.set(-1);
        Some(MyRefMut { cell: self })
    }
}

impl<T> Deref for MyRef<'_, T> {
    type Target = T;
    fn deref(&self) -> &T {
        unsafe { &*self.cell.value.get() }
    }
}

impl<T> Drop for MyRef<'_, T> {
    fn drop(&mut self) {
        self.cell.borrows.set(self.cell.borrows.get() - 1);
    }
}

impl<T> Deref for MyRefMut<'_, T> {
    type Target = T;
    fn deref(&self) -> &T {
        unsafe { &*self.cell.value.get() }
    }
}

impl<T> DerefMut for MyRefMut<'_, T> {
    fn deref_mut(&mut self) -> &mut T {
        unsafe { &mut *self.cell.value.get() }
    }
}

impl<T> Drop for MyRefMut<'_, T> {
    fn drop(&mut self) {
        self.cell.borrows.set(0);
    }
}

pub fn case_ref_cell() -> i32 {
    let c: MyRefCell<i32> = MyRefCell::new(1);
    {
        let mut m: MyRefMut<'_, i32> = c.borrow_mut().unwrap();
        *m += 4;
    }
    let a: MyRef<'_, i32> = c.borrow().unwrap();
    let b: MyRef<'_, i32> = c.borrow().unwrap();
    *a * 10 + *b
}

pub fn case_ref_cell_refuses() -> [bool; 4] {
    let c: MyRefCell<i32> = MyRefCell::new(1);
    let a: Option<MyRef<'_, i32>> = c.borrow();
    let while_shared: bool = c.borrow_mut().is_some();
    drop(a);
    let m: Option<MyRefMut<'_, i32>> = c.borrow_mut();
    let while_mutable: bool = c.borrow().is_some();
    let twice: bool = c.borrow_mut().is_some();
    drop(m);
    [while_shared, while_mutable, twice, c.borrow_mut().is_some()]
}

struct Inner<T> {
    count: MyCell<usize>,
    value: T,
}

struct MyRc<T> {
    p: NonNull<Inner<T>>,
    owned: PhantomData<Inner<T>>,
}

impl<T> MyRc<T> {
    fn new(x: T) -> MyRc<T> {
        let b: Box<Inner<T>> = Box::new(Inner {
            count: MyCell::new(1),
            value: x,
        });
        MyRc {
            p: unsafe { NonNull::new_unchecked(Box::into_raw(b)) },
            owned: PhantomData,
        }
    }

    fn inner(&self) -> &Inner<T> {
        unsafe { self.p.as_ref() }
    }

    fn count(r: &MyRc<T>) -> usize {
        r.inner().count.get()
    }

    fn get_mut(r: &mut MyRc<T>) -> Option<&mut T> {
        if r.inner().count.get() == 1 {
            Some(unsafe { &mut (*r.p.as_ptr()).value })
        } else {
            None
        }
    }
}

impl<T> Clone for MyRc<T> {
    fn clone(&self) -> Self {
        let inner: &Inner<T> = self.inner();
        inner.count.set(inner.count.get() + 1);
        MyRc {
            p: self.p,
            owned: PhantomData,
        }
    }
}

impl<T> Deref for MyRc<T> {
    type Target = T;
    fn deref(&self) -> &T {
        &self.inner().value
    }
}

impl<T> Drop for MyRc<T> {
    fn drop(&mut self) {
        let n: usize = self.inner().count.get();
        self.inner().count.set(n - 1);
        if n == 1 {
            unsafe {
                drop(Box::from_raw(self.p.as_ptr()));
            }
        }
    }
}

pub fn case_rc() -> usize {
    let a: MyRc<i32> = MyRc::new(5);
    let b: MyRc<i32> = a.clone();
    let two: usize = MyRc::count(&a);
    {
        let _c: MyRc<i32> = b.clone();
    }
    drop(a);
    two * 100 + MyRc::count(&b) * 10 + *b as usize
}

pub fn case_rc_get_mut() -> i32 {
    let mut a: MyRc<i32> = MyRc::new(5);
    if let Some(x) = MyRc::get_mut(&mut a) {
        *x += 1;
    }
    let b: MyRc<i32> = a.clone();
    let shared: bool = MyRc::get_mut(&mut a).is_none();
    *b * 10 + shared as i32
}

struct Tree {
    value: i32,
    children: MyRefCell<Vec<MyRc<Tree>>>,
}

fn total(t: &Tree) -> i32 {
    let mut n: i32 = t.value;
    let children: MyRef<'_, Vec<MyRc<Tree>>> = t.children.borrow().unwrap();
    for i in 0..children.len() {
        n += total(&children[i]);
    }
    n
}

pub fn case_shared_tree() -> i32 {
    let leaf: MyRc<Tree> = MyRc::new(Tree {
        value: 1,
        children: MyRefCell::new(Vec::new()),
    });
    let a: MyRc<Tree> = MyRc::new(Tree {
        value: 10,
        children: MyRefCell::new(vec![leaf.clone(), leaf.clone()]),
    });
    let root: Tree = Tree {
        value: 100,
        children: MyRefCell::new(vec![a.clone(), leaf.clone()]),
    };
    a.children.borrow_mut().unwrap().push(leaf.clone());
    total(&root) * 10 + MyRc::count(&leaf) as i32
}
