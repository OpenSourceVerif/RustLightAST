// Closures that are kept as bytes, with functions that know their type.
use std::alloc::{alloc, dealloc, Layout};

use std::mem::{self, ManuallyDrop, MaybeUninit};

use std::ptr;

struct Blob { data: *mut u8, layout: Layout, drop: unsafe fn(*mut u8) }

unsafe fn drop_as<T>(p: *mut u8) { unsafe { ptr::drop_in_place(p as *mut T) } }

impl Blob {
    fn new<T>(x: T) -> Blob {
        let layout = Layout::new::<T>();
        let data = if layout.size() == 0 { layout.align() as *mut u8 } else { unsafe { alloc(layout) } };
        let x = ManuallyDrop::new(x);
        unsafe { ptr::copy_nonoverlapping(&raw const x as *const u8, data, mem::size_of::<T>()); }
        Blob { data, layout, drop: drop_as::<T> }
    }
    unsafe fn get<T>(&self) -> &T { unsafe { &*(self.data as *const T) } }
    unsafe fn take<T>(self) -> T {
        let mut x = MaybeUninit::<T>::uninit();
        unsafe {
            ptr::copy_nonoverlapping(self.data, x.as_mut_ptr() as *mut u8, mem::size_of::<T>());
            if self.layout.size() != 0 { dealloc(self.data, self.layout); }
            mem::forget(self);
            x.assume_init()
        }
    }
}

impl Drop for Blob {
    fn drop(&mut self) { unsafe { (self.drop)(self.data); if self.layout.size() != 0 { dealloc(self.data, self.layout); } } }
}

fn call<F: Fn(u32) -> u32>(b: &Blob, _f: &F, x: u32) -> u32 { unsafe { b.get::<F>()(x) } }

fn erase<F: Fn(u32) -> u32>(f: F) -> (Blob, unsafe fn(*const u8, u32) -> u32) {
    unsafe fn run<F: Fn(u32) -> u32>(p: *const u8, x: u32) -> u32 { unsafe { (*(p as *const F))(x) } }
    (Blob::new(f), run::<F>)
}

pub fn case_closure() -> u32 {
    let k = 5u32; let (b, run) = erase(move |x| x + k); unsafe { run(b.data, 1) }
}

pub fn case_closure_with_a_vec() -> u32 {
    let k = vec![5u32, 6]; let (b, run) = erase(move |x| x + k[1]); unsafe { run(b.data, 1) }
}

pub fn case_closure_without_captures() -> u32 {
    let (b, run) = erase(|x| x + 2); unsafe { run(b.data, 1) }
}

pub fn case_closure_by_reference() -> u32 {
    let k = 5u32; let (b, run) = erase(|x| x + k); unsafe { run(b.data, 1) }
}

pub fn case_two_closures() -> u32 {
    let a = 1u32; let f = move |x: u32| x + a; let b = Blob::new(f); call(&b, &f, 3)
}
