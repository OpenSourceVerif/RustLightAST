// K. the functions of the library, each called once at least

use std::alloc::{Layout, alloc, dealloc};
use std::cell::{Cell, RefCell, UnsafeCell};
use std::mem::{ManuallyDrop, MaybeUninit};
use std::ptr::NonNull;
use std::rc::{Rc, Weak};

pub fn case_pointers() -> i32 {
    let mut a = [1, 2, 3, 4];
    let p: *mut i32 = a.as_mut_ptr();
    unsafe {
        let q = p.add(3).sub(1).offset(-1).wrapping_add(1).wrapping_sub(1);
        q.write(q.read() * 10);
        let old = q.replace(5) + std::ptr::replace(p, 6);
        q.swap(p);
        std::ptr::swap(p.add(2), p.add(3));
        let d = q.offset_from(p) as i32;
        let n = q.cast_const().cast_mut().cast::<i32>();
        std::ptr::write(n, std::ptr::read(n) + 1);
        std::ptr::copy(p, p.add(1), 2);
        let mut b = [0; 2];
        std::ptr::copy_nonoverlapping(p.add(2), b.as_mut_ptr(), 2);
        let eq = std::ptr::eq(&a[0], p) && !p.is_null() && std::ptr::null_mut::<i32>().is_null();
        old * 1000 + d * 100 + b[0] * 10 + b[1] + eq as i32
    }
}

pub fn case_pointer_references() -> i32 {
    let mut x = 5;
    let p = &raw mut x;
    let c = p as *const i32;
    unsafe {
        if let Some(r) = p.as_mut() {
            *r += 1;
        }
        let none = std::ptr::null::<i32>().as_ref().is_none();
        *c.as_ref().unwrap() * 10 + none as i32
    }
}

struct Loud<'a>(&'a Cell<i32>, i32);

impl Drop for Loud<'_> {
    fn drop(&mut self) {
        self.0.set(self.0.get() * 10 + self.1);
    }
}

pub fn case_drop_in_place() -> i32 {
    let log = Cell::new(0);
    let mut a = ManuallyDrop::new(Loud(&log, 1));
    let mut b = ManuallyDrop::new(Loud(&log, 2));
    let c = ManuallyDrop::new(Loud(&log, 3));
    unsafe {
        std::ptr::drop_in_place(&mut *a);
        ManuallyDrop::drop(&mut b);
    }
    drop(ManuallyDrop::into_inner(c));
    let mut d = ManuallyDrop::new(Loud(&log, 4));
    d.1 += 1;
    let e = unsafe { ManuallyDrop::take(&mut d) };
    std::mem::forget(Loud(&log, 9));
    e.0.get() * 10 + e.1
}

pub fn case_non_null() -> i32 {
    let mut x = 5;
    let mut p = NonNull::from(&mut x);
    let q = unsafe { NonNull::new_unchecked(p.as_ptr()) };
    let copy = p;
    unsafe {
        *p.as_mut() += 1;
        *copy.as_ptr() += 1;
        let empty = NonNull::new(std::ptr::null_mut::<i32>()).is_none();
        let _: NonNull<u8> = NonNull::dangling();
        *q.as_ref() * 10 + empty as i32
    }
}

pub fn case_boxes() -> i32 {
    let p = Box::into_raw(Box::new(5));
    let b = unsafe {
        *p += 1;
        Box::from_raw(p)
    };
    let r: &mut i32 = Box::leak(b);
    *r += 1;
    let n = *r;
    drop(unsafe { Box::from_raw(r) });
    n
}

pub fn case_slices() -> i32 {
    let mut a = [1, 2, 3, 4, 5];
    a.swap(0, 4);
    let n = a.len() as i32 + a.is_empty() as i32;
    let (l, r) = a.split_at(2);
    let first = l[1] * 10 + r[0] + r.len() as i32;
    {
        let (l, r) = a.split_at_mut(1);
        std::mem::swap(&mut l[0], &mut r[0]);
    }
    let s = unsafe { std::slice::from_raw_parts(a.as_ptr().add(1), 2) };
    let k = s[0] * 10 + s[1];
    let t = unsafe { std::slice::from_raw_parts_mut(a.as_mut_ptr(), 2) };
    t[1] = 7;
    let m = *a.last().unwrap() + *a.get(1).unwrap() + a.get(9).is_none() as i32;
    if let Some(x) = a.get_mut(0) {
        *x = 8;
    }
    let u = unsafe { *a.get_unchecked(0) + { *a.get_unchecked_mut(1) = 1; 1 } };
    n * 10000000 + first * 100000 + k * 1000 + m * 10 + u
}

pub fn case_memory() -> i32 {
    let mut a = 1;
    let mut b = 2;
    std::mem::swap(&mut a, &mut b);
    let c = std::mem::replace(&mut a, 7);
    let d = std::mem::take(&mut b);
    a * 1000 + b * 100 + c * 10 + d
}

pub fn case_cells() -> i32 {
    let mut c = Cell::new(1);
    let d = Cell::new(2);
    c.set(3);
    c.swap(&d);
    let old = d.replace(8);
    *c.get_mut() += 1;
    unsafe { *c.as_ptr() += 1 };
    let t = d.take();
    let mut u = UnsafeCell::new(5);
    *u.get_mut() += 1;
    unsafe { *u.get() += 1 };
    old * 10000 + t * 1000 + d.get() * 100 + c.into_inner() * 10 + u.into_inner()
}

pub fn case_ref_cells() -> i32 {
    let mut c = RefCell::new(1);
    *c.borrow_mut() += 1;
    let refused = {
        let r = c.borrow();
        let s = c.try_borrow().is_ok();
        c.try_borrow_mut().is_err() && s && *r == 2
    };
    let old = c.replace(5);
    *c.get_mut() += 1;
    old * 100 + refused as i32 * 10 + c.into_inner()
}

pub fn case_uninitialised() -> i32 {
    let mut u: MaybeUninit<i32> = MaybeUninit::uninit();
    *u.write(5) += 1;
    unsafe {
        *u.as_mut_ptr() += 1;
        *u.assume_init_mut() += 1;
        let n = *u.assume_init_ref() * 100 + *u.as_ptr() * 10;
        n + u.assume_init() + MaybeUninit::new(1).assume_init()
    }
}

pub fn case_allocation() -> i32 {
    let one = Layout::new::<i32>();
    let many = Layout::array::<i32>(3).unwrap();
    unsafe {
        let p = alloc(one) as *mut i32;
        p.write(5);
        let q: *mut i32 = alloc(many).cast();
        q.add(2).write(*p + 1);
        let n = *q.add(2);
        dealloc(p as *mut u8, one);
        dealloc(q.cast(), many);
        n
    }
}

pub fn case_counted() -> i32 {
    let mut a = Rc::new(5);
    *Rc::get_mut(&mut a).unwrap() += 1;
    let b = Rc::clone(&a);
    let w: Weak<i32> = Rc::downgrade(&a);
    let counts = Rc::strong_count(&a) * 10 + Rc::weak_count(&b) + w.strong_count();
    let same = Rc::ptr_eq(&a, &b) && Rc::get_mut(&mut a).is_none();
    *Rc::make_mut(&mut a) += 1;
    let p = Rc::into_raw(b);
    let c = unsafe {
        Rc::increment_strong_count(p);
        Rc::decrement_strong_count(p);
        Rc::from_raw(p)
    };
    let up = *w.upgrade().unwrap();
    let kept = Rc::try_unwrap(c).ok().unwrap();
    let gone = w.upgrade().is_none() && Weak::<i32>::new().upgrade().is_none();
    let last = unsafe { *Rc::as_ptr(&a) };
    let inner = Rc::into_inner(a).unwrap();
    counts as i32 * 100000 + same as i32 * 10000 + up * 1000 + kept * 100 + gone as i32 * 10 + (last == inner) as i32
}

pub fn case_vectors() -> i32 {
    let mut v: Vec<i32> = Vec::with_capacity(4);
    let room = v.capacity() >= 4;
    v.push(1);
    v.push(3);
    v.insert(1, 2);
    let r = v.remove(0);
    let e = Vec::<i32>::new().is_empty() && Vec::from([1, 2]).len() == 2 && vec![3; 4][3] == 3;
    let n = v.as_slice().len() as i32;
    v.as_mut_slice()[0] = 5;
    v.reserve(10);
    unsafe {
        *v.as_mut_ptr().add(1) += 1;
        v.as_mut_ptr().add(2).write(9);
        v.set_len(3);
    }
    let sum = unsafe { *v.as_ptr() + *v.as_ptr().add(2) };
    let p = v.pop();
    v.truncate(1);
    let left = v.len() as i32;
    v.clear();
    (room && e) as i32 * 100000 + r * 10000 + n * 1000 + sum * 10 + left + p.unwrap() + v.len() as i32
}

pub fn case_options() -> i32 {
    let mut o = Some(3);
    if let Some(x) = o.as_mut() {
        *x += 1;
    }
    *o.insert(6) += 1;
    let old = o.replace(8);
    let taken = o.take();
    let r: Result<i32, u8> = taken.ok_or(1);
    let e: Result<i32, u8> = o.ok_or(2);
    let mapped = r.map(|x| x + 1).map_err(|e| e as i32);
    let next = mapped.and_then(|x| if x > 100 { Ok(x) } else { Err(x) });
    let k = next.unwrap_err() * 100 + e.err().unwrap() as i32 * 10;
    k + old.unwrap() + o.as_ref().is_none() as i32 + r.as_ref().is_ok() as i32 + e.is_err() as i32 + r.unwrap_or(0)
}

pub fn case_unwinding() -> i32 {
    let r = std::panic::catch_unwind(|| if true { panic!("inside") } else { 5 });
    let s = std::panic::catch_unwind(|| 6);
    r.is_err() as i32 * 10 + s.unwrap()
}

pub fn case_transmute() -> i32 {
    let x: [i32; 2] = unsafe { std::mem::transmute([1, 2]) };
    x[0] * 10 + x[1]
}

pub fn case_strings() -> usize {
    let s = "abc";
    s.len() * 1000 + s.as_bytes()[1] as usize
}
