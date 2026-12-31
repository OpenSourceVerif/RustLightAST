// L. Type parameters with the bound `?Sized`: functions, structs, implementations, `where`

use std::cell::{Cell, RefCell, UnsafeCell};
use std::marker::PhantomData;
use std::mem::size_of_val;
use std::ops::Deref;
use std::ptr::NonNull;
use std::rc::{Rc, Weak};

fn size<T: ?Sized>(t: &T) -> usize {
    size_of_val(t)
}

pub fn case_function() -> usize {
    size(&[1, 2, 3][..]) * 1000 + size("abcde") * 100 + size(&1u8) * 10 + size::<[u16]>(&[1, 2])
}

trait Length {
    fn length(&self) -> usize;
}

impl Length for [i32] {
    fn length(&self) -> usize {
        self.len()
    }
}

impl Length for str {
    fn length(&self) -> usize {
        self.len() + 1
    }
}

impl Length for i32 {
    fn length(&self) -> usize {
        100
    }
}

impl<T: ?Sized + Length> Length for &T {
    fn length(&self) -> usize {
        (**self).length() + 1000
    }
}

impl<T> Length for Box<T>
where
    T: Length + ?Sized,
{
    fn length(&self) -> usize {
        (**self).length() + 2000
    }
}

fn length<T: ?Sized + Length>(t: &T) -> usize {
    t.length()
}

fn length_where<T>(t: &T) -> usize
where
    T: ?Sized + Length,
{
    t.length()
}

pub fn case_with_a_trait() -> usize {
    length(&[1, 2, 3][..]) * 10 + length("abcde") + length(&5) + length_where("a")
}

pub fn case_implementations_for_pointers() -> usize {
    let b: Box<[i32]> = Box::new([1, 2]);
    length(&"abc") + length(&b) + length(&&5)
}

struct Owner<T: ?Sized> {
    pointer: NonNull<T>,
    marker: PhantomData<T>,
}

impl<T: ?Sized> Owner<T> {
    fn new(b: Box<T>) -> Self {
        Owner { pointer: unsafe { NonNull::new_unchecked(Box::into_raw(b)) }, marker: PhantomData }
    }
}

impl<T: ?Sized> Deref for Owner<T> {
    type Target = T;
    fn deref(&self) -> &T {
        unsafe { self.pointer.as_ref() }
    }
}

impl<T: ?Sized> Drop for Owner<T> {
    fn drop(&mut self) {
        unsafe { drop(Box::from_raw(self.pointer.as_ptr())) }
    }
}

pub fn case_box_of_the_crate() -> i32 {
    let b: Box<[i32]> = Box::new([1, 2, 3]);
    let slice = Owner::new(b);
    let number = Owner::new(Box::new(5));
    slice[2] * 100 + slice.len() as i32 * 10 + *number
}

struct Shared<'a, T: ?Sized> {
    r: &'a T,
}

impl<'a, T: ?Sized> Clone for Shared<'a, T> {
    fn clone(&self) -> Self {
        Shared { r: self.r }
    }
}

impl<'a, T: ?Sized> Copy for Shared<'a, T> {}

pub fn case_reference_in_a_struct() -> usize {
    let a = Shared { r: "abc" };
    let b = a;
    let c = b.clone();
    a.r.len() * 100 + b.r.len() * 10 + c.r.len()
}

struct Mutex<T: ?Sized> {
    locked: Cell<bool>,
    value: UnsafeCell<T>,
}

impl<T: ?Sized> Mutex<T> {
    fn with<R>(&self, f: impl FnOnce(&mut T) -> R) -> Option<R> {
        if self.locked.replace(true) {
            return None;
        }
        let r = f(unsafe { &mut *self.value.get() });
        self.locked.set(false);
        Some(r)
    }
}

pub fn case_sized_argument() -> i32 {
    let m = Mutex { locked: Cell::new(false), value: UnsafeCell::new([1, 2]) };
    m.with(|a| a[0] = 5);
    let inner = m.with(|_| m.with(|_| ()).is_none()).unwrap();
    m.with(|a| a[0] * 10 + a[1]).unwrap() + inner as i32
}

fn address<T: ?Sized>(p: *const T) -> usize {
    p as *const u8 as usize
}

pub fn case_raw_pointers() -> usize {
    let a = [1u8, 2, 3];
    address(&a[1..]) - address(&a) + address(&a[..] as *const [u8]) - address(&a[0])
}

pub fn case_weak_slices() -> u32 {
    let r: Rc<[u32]> = Rc::new([1, 2, 3]);
    let w: Weak<[u32]> = Rc::downgrade(&r);
    let s = w.upgrade().unwrap();
    let n = s[1] * 10 + Rc::strong_count(&s) as u32;
    drop((r, s));
    n * 10 + w.upgrade().is_none() as u32
}

pub fn case_rc_of_a_slice() -> usize {
    let mut r: Rc<[u32]> = Rc::new([1, 2, 3]);
    Rc::get_mut(&mut r).unwrap()[0] = 7;
    let s = r.clone();
    let same = Rc::ptr_eq(&r, &s);
    let shared = Rc::get_mut(&mut r).is_none();
    drop(s);
    let p = Rc::into_raw(r);
    let q = unsafe {
        Rc::increment_strong_count(p);
        Rc::decrement_strong_count(p);
        Rc::from_raw(p)
    };
    q[0] as usize * 100 + same as usize * 10 + shared as usize + Rc::strong_count(&q)
}

pub fn case_non_null_slices() -> usize {
    let mut a = [1u32, 2, 3];
    let p: NonNull<[u32]> = NonNull::from(&mut a[..]);
    let q = p.cast::<u32>();
    let n = unsafe { p.as_ref().len() };
    unsafe { *q.as_ptr() = 4 };
    let first = NonNull::new(p.as_ptr()).unwrap();
    n * 100 + p.len() * 10 + unsafe { first.as_ref()[0] } as usize
}

fn call<F: ?Sized + Fn(i32) -> i32>(f: &F) -> i32 {
    f(1)
}

fn call_shared<F: ?Sized + Fn(i32) -> i32>(f: Rc<F>) -> i32 {
    f(2)
}

fn call_mut<F: ?Sized + FnMut(i32) -> i32>(f: &mut F) -> i32 {
    f(1) + f(2)
}

pub fn case_callables() -> i32 {
    let b: Box<dyn Fn(i32) -> i32> = Box::new(|x| x + 1);
    let r: Rc<dyn Fn(i32) -> i32> = Rc::new(|x| x + 2);
    call(&*b) * 100 + call(&|x| x) * 10 + call_shared(r) + call_shared(Rc::new(|x| x))
}

pub fn case_mutable_callables() -> i32 {
    let mut m = 5;
    call_mut(&mut |x| {
        m += x;
        m
    })
}

fn sized<T: Sized>(t: T) -> T {
    t
}

pub fn case_sized() -> i32 {
    sized(3)
}

pub fn case_ref_cell() -> i32 {
    fn first<T: Copy>(r: &RefCell<Vec<T>>) -> T {
        r.borrow()[0]
    }
    first(&RefCell::new(vec![4]))
}

trait Twice {
    fn number(&self) -> i32;
    fn twice(self) -> i32
    where
        Self: Sized,
    {
        self.number() * 2
    }
    fn bytes(&self) -> usize {
        size_of_val(self)
    }
}

impl Twice for i32 {
    fn number(&self) -> i32 {
        *self
    }
}

impl Twice for [u16] {
    fn number(&self) -> i32 {
        7
    }
}

pub fn case_self_with_a_size() -> i32 {
    let a: &[u16] = &[1, 2];
    3.twice() + a.number() * 10 + a.bytes() as i32 * 100
}

fn of_reference(t: &(impl Twice + ?Sized)) -> i32 {
    t.number()
}

pub fn case_parameter_with_an_impl_type() -> i32 {
    of_reference(&[1u16][..]) * 10 + of_reference(&5)
}

struct Tag<T: ?Sized>(PhantomData<T>);

pub fn case_phantom_data() -> usize {
    let t: Tag<str> = Tag(PhantomData);
    let u: Tag<[u8]> = Tag(PhantomData);
    size_of::<Tag<str>>() + size_of_val(&t) + size_of_val(&u)
}
