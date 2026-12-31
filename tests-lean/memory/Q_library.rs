// Q. More functions of the library that work on memory

use std::alloc::{Layout, alloc, dealloc};
use std::cell::{Cell, UnsafeCell};
use std::mem::{self, ManuallyDrop, MaybeUninit};
use std::ptr::{self, NonNull};
use std::rc::{Rc, Weak};

pub fn case_get_unchecked() -> i32 {
    let mut a: [i32; 3] = [1, 2, 3];
    unsafe { *a.get_unchecked_mut(1) += 5; *a.get_unchecked(1) + *a.as_slice().get_unchecked(2) }
}

pub fn case_split_at_unchecked() -> i32 {
    let mut a: [i32; 4] = [1, 2, 3, 4];
    let (x, y) = unsafe { a.split_at_mut_unchecked(2) };
    x[0] += y[1];
    a[0]
}

pub fn case_string_raw_parts() -> usize {
    let s: String = String::from("hello");
    let mut s: ManuallyDrop<String> = ManuallyDrop::new(s);
    let (p, n, c) = (s.as_mut_ptr(), s.len(), s.capacity());
    let t: String = unsafe { String::from_raw_parts(p, n, c) };
    t.len()
}

pub fn case_string_from_utf8_unchecked() -> usize {
    let v: Vec<u8> = vec![104, 105];
    let s: String = unsafe { String::from_utf8_unchecked(v) };
    s.len() + s.as_bytes()[0] as usize
}

pub fn case_str_from_raw() -> usize {
    let b: [u8; 3] = [97, 98, 99];
    let s: &str = unsafe { std::str::from_utf8_unchecked(std::slice::from_raw_parts(b.as_ptr(), 2)) };
    s.len() + s.as_ptr().is_null() as usize
}

pub fn case_string_as_mut_vec() -> u8 {
    let mut s: String = String::from("abc");
    unsafe { s.as_mut_vec()[1] = b'x'; }
    s.as_bytes()[1]
}

pub fn case_cell_from_mut_single() -> i32 {
    let mut a: i32 = 1;
    let c: &Cell<i32> = Cell::from_mut(&mut a);
    c.set(c.get() + 1);
    a
}

pub fn case_nonnull_slice() -> usize {
    let mut a: [u8; 4] = [1, 2, 3, 4];
    let p: NonNull<u8> = NonNull::new(a.as_mut_ptr()).unwrap();
    let s: NonNull<[u8]> = NonNull::slice_from_raw_parts(p, 3);
    unsafe { s.len() + s.as_ref()[2] as usize }
}

pub fn case_nonnull_methods() -> i32 {
    let mut a: [i32; 3] = [1, 2, 3];
    let p: NonNull<i32> = NonNull::from(&mut a[0]);
    unsafe {
        p.add(1).write(7);
        let q: NonNull<i32> = p.offset(2);
        let n: i32 = q.sub(1).read();
        n + q.offset_from(p) as i32 + p.as_ptr().read()
    }
}

pub fn case_weak_raw() -> i32 {
    let r: Rc<i32> = Rc::new(5);
    let w: Weak<i32> = Rc::downgrade(&r);
    let p: *const i32 = w.into_raw();
    let n: i32 = unsafe { *p };
    let w: Weak<i32> = unsafe { Weak::from_raw(p) };
    n + w.strong_count() as i32
}

pub fn case_rc_slice() -> usize {
    let r: Rc<[i32]> = Rc::new([1, 2, 3]);
    r.len() + Rc::strong_count(&r)
}

pub fn case_box_raw_slice() -> i32 {
    let b: Box<[i32]> = vec![1, 2, 3].into_boxed_slice();
    let p: *mut [i32] = Box::into_raw(b);
    unsafe { (*p)[1] = 9; let b: Box<[i32]> = Box::from_raw(p); b[1] + b.len() as i32 }
}

pub fn case_box_dyn_raw() -> i32 {
    let b: Box<dyn Fn(i32) -> i32> = Box::new(|x| x + 1);
    let p: *mut dyn Fn(i32) -> i32 = Box::into_raw(b);
    let b: Box<dyn Fn(i32) -> i32> = unsafe { Box::from_raw(p) };
    b(4)
}

pub fn case_vec_spare() -> i32 {
    let mut v: Vec<i32> = Vec::with_capacity(4);
    v.push(1);
    let s: &mut [MaybeUninit<i32>] = v.spare_capacity_mut();
    s[0].write(8);
    unsafe { v.set_len(2); }
    v[1] + v.len() as i32
}

pub fn case_vec_into_raw_parts() -> i32 {
    let mut v: Vec<Box<i32>> = vec![Box::new(1), Box::new(2)];
    let p: *mut Box<i32> = v.as_mut_ptr();
    unsafe {
        let x: Box<i32> = p.read();
        p.write(Box::new(*x + 10));
        ptr::drop_in_place(p.add(1));
        v.set_len(1);
    }
    *v[0]
}

pub fn case_uninit_slices() -> i32 {
    let mut a: [MaybeUninit<i32>; 3] = [MaybeUninit::uninit(); 3];
    for x in &mut a { x.write(4); }
    let s: &[i32] = unsafe { &*(&raw const a[..] as *const [i32]) };
    s[0] + s[2]
}

pub fn case_layout_of_value() -> usize {
    let a: [u16; 3] = [0; 3];
    let l: Layout = Layout::for_value(&a);
    l.size() * 10 + l.align()
}

pub fn case_byte_offsets() -> i32 {
    let a: [i32; 3] = [1, 2, 3];
    let p: *const i32 = a.as_ptr();
    unsafe { *p.byte_add(8) + p.add(2).byte_offset_from(p) as i32 + *p.add(1).byte_sub(4) }
}

pub fn case_swap_elements() -> i32 {
    let mut a: [i32; 4] = [1, 2, 3, 4];
    let p: *mut i32 = a.as_mut_ptr();
    unsafe { ptr::swap(p, p.add(3)); p.copy_to(p.add(1), 1); p.add(2).copy_from(p.add(3), 1); }
    a[0] * 1000 + a[1] * 100 + a[2] * 10 + a[3]
}

pub fn case_unsafe_cell_raw() -> i32 {
    let c: UnsafeCell<i32> = UnsafeCell::new(3);
    let p: *const UnsafeCell<i32> = &raw const c;
    unsafe { *UnsafeCell::raw_get(p) = 5; *c.get() }
}

pub fn case_pointer_is_aligned() -> bool {
    let a: [u32; 2] = [1, 2];
    let p: *const u8 = a.as_ptr() as *const u8;
    a.as_ptr().is_aligned() && !(p.wrapping_add(1) as *const u32).is_aligned()
}

pub fn case_cast_mut_const() -> i32 {
    let mut x: i32 = 1;
    let p: *const i32 = (&raw mut x).cast_const();
    unsafe { *p.cast_mut() = 4; }
    x
}

pub fn case_array_of_pointers() -> i32 {
    let (mut a, mut b) = (1, 2);
    let ps: [*mut i32; 2] = [&raw mut a, &raw mut b];
    for p in ps { unsafe { *p *= 10; } }
    a + b
}

pub fn case_null_slice() -> usize {
    let p: *const [i32] = ptr::slice_from_raw_parts(ptr::null::<i32>(), 3);
    p.len() + p.is_null() as usize
}

pub fn case_take_box_from_option() -> i32 {
    let mut o: Option<Box<i32>> = Some(Box::new(1));
    let p: *mut Option<Box<i32>> = &raw mut o;
    let b: Box<i32> = unsafe { (*p).take().unwrap_unchecked() };
    *b + o.is_none() as i32
}

pub fn case_alloc_array_of_structs() -> u32 {
    let l: Layout = Layout::array::<(u8, u32)>(3).unwrap();
    unsafe {
        let p: *mut (u8, u32) = alloc(l).cast::<(u8, u32)>();
        for i in 0..3 { p.add(i).write((i as u8, i as u32 * 2)); }
        let s: &[(u8, u32)] = std::slice::from_raw_parts(p, 3);
        let n: u32 = s[2].1 + s[1].0 as u32;
        dealloc(p.cast(), l);
        n + l.size() as u32
    }
}

pub fn case_mem_replace_uninit() -> i32 {
    let mut v: Vec<i32> = vec![1, 2];
    let w: Vec<i32> = mem::take(&mut v);
    w.len() as i32 * 10 + v.len() as i32
}

pub fn case_forget_unsized() -> usize {
    let s: &'static mut [i32] = Box::leak(vec![1, 2].into_boxed_slice());
    s[0] = 3;
    let b: Box<[i32]> = unsafe { Box::from_raw(s) };
    b.len() + b[0] as usize
}
