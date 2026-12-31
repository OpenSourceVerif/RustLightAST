// L. The type of a closure: its size, its copies by bytes, and the types of functions

use std::alloc::{alloc, dealloc, Layout};
use std::mem::{self, ManuallyDrop, MaybeUninit};
use std::ptr;

fn size<F>(_: &F) -> usize {
    mem::size_of::<F>()
}

fn align<F>(_: &F) -> usize {
    mem::align_of::<F>()
}

fn drops<F>(_: &F) -> bool {
    mem::needs_drop::<F>()
}

fn add_one(x: i32) -> i32 {
    x + 1
}

pub fn case_size_by_value() -> usize {
    let a = 1u8;
    let b = 2u32;
    let f = move || b + a as u32;
    size(&f) * 10 + align(&f) + f() as usize
}

pub fn case_size_by_reference() -> usize {
    let a = 1u8;
    let f = || a;
    size(&f) + f() as usize
}

pub fn case_size_without_captures() -> usize {
    let f = |x: i32| x;
    size(&f) + f(3) as usize
}

pub fn case_size_of_functions() -> usize {
    let p: fn(i32) -> i32 = add_one;
    size(&add_one) * 100 + size(&p) + size(&mem::drop::<i32>)
}

pub fn case_size_of_boxed() -> usize {
    let a = 1u32;
    let b = Box::new(move || a);
    let d: Box<dyn Fn() -> u32> = Box::new(move || a);
    mem::size_of_val(&b) + mem::size_of_val(&d) * 10 + mem::size_of_val(&*d)
}

struct Holder<F: Fn() -> u32> {
    call: F,
    n: u8,
}

pub fn case_in_a_struct() -> usize {
    let b = 2u32;
    let w = Holder { call: move || b, n: 1 };
    size(&w) + (w.call)() as usize + w.n as usize
}

pub fn case_needs_drop() -> i32 {
    let v = vec![1];
    let a = 1;
    let number = move || a;
    let borrowed = || v.len();
    let r = drops(&number) as i32 + drops(&borrowed) as i32 * 2;
    let owner = move || v.len();
    r + drops(&owner) as i32 * 4
}

pub fn case_copy_by_bytes() -> u32 {
    fn twice<F: FnOnce() -> u32>(f: F) -> u32 {
        let f = ManuallyDrop::new(f);
        let mut g = MaybeUninit::<F>::uninit();
        unsafe {
            ptr::copy_nonoverlapping(&raw const f as *const u8, g.as_mut_ptr() as *mut u8, mem::size_of::<F>());
            g.assume_init()()
        }
    }
    let v = vec![4u32, 5];
    let k = 7;
    twice(move || v[0] + v[1]) + twice(|| k)
}

unsafe fn call_erased<F: Fn(i32) -> i32>(data: *const u8, x: i32) -> i32 {
    unsafe { (*(data as *const F))(x) }
}

unsafe fn drop_erased<F>(data: *mut u8) {
    unsafe { ptr::drop_in_place(data as *mut F) }
}

struct Erased {
    data: *mut u8,
    layout: Layout,
    call: unsafe fn(*const u8, i32) -> i32,
    drop: unsafe fn(*mut u8),
}

impl Erased {
    fn new<F: Fn(i32) -> i32>(f: F) -> Erased {
        let layout = Layout::new::<F>();
        let data = if layout.size() == 0 { ptr::dangling_mut::<F>() as *mut u8 } else { unsafe { alloc(layout) } };
        unsafe { (data as *mut F).write(f) };
        Erased { data, layout, call: call_erased::<F>, drop: drop_erased::<F> }
    }
    fn call(&self, x: i32) -> i32 {
        unsafe { (self.call)(self.data, x) }
    }
}

impl Drop for Erased {
    fn drop(&mut self) {
        unsafe {
            (self.drop)(self.data);
            if self.layout.size() != 0 {
                dealloc(self.data, self.layout);
            }
        }
    }
}

pub fn case_erased() -> i32 {
    let v = vec![10, 20];
    let k = 5;
    let fs = [Erased::new(move |x| x + v[1]), Erased::new(|x| x * k), Erased::new(|x| x), Erased::new(add_one)];
    fs[0].call(1) + fs[1].call(2) + fs[2].call(3) + fs[3].call(4)
}

pub fn case_raw_without_captures() -> i32 {
    let p: *mut dyn Fn(i32) -> i32 = Box::into_raw(Box::new(|x| x + 1));
    let b = unsafe { Box::from_raw(p) };
    b(4)
}

pub fn case_copy_bound() -> i32 {
    fn both<F: Fn() -> i32 + Copy>(f: F) -> i32 {
        let g = f;
        f() + g()
    }
    let a = 3;
    both(move || a)
}

pub fn case_same_type_twice() -> i32 {
    fn two<F: Fn(i32) -> i32>(a: F, b: F) -> i32 {
        a(1) + b(2)
    }
    let a = 3;
    let f = |x| x + a;
    two(f, f)
}

pub fn case_common_pointer() -> i32 {
    fn double(x: i32) -> i32 {
        x * 2
    }
    let fs = [add_one, double, |x| x - 1];
    let g = match fs.len() {
        3 => double,
        _ => add_one,
    };
    fs[0](1) + fs[1](1) + fs[2](1) + g(10)
}
