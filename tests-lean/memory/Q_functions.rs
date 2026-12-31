// The functions of the library that work on memory, one by one.
use std::alloc::{self, Layout};
use std::cell::{Cell, UnsafeCell};
use std::mem::{self, ManuallyDrop, MaybeUninit};
use std::ptr::{self, NonNull};
use std::rc::Rc;

pub fn case_cast_const_mut() -> i32 {
    let mut x: i32 = 1;
    let p: *mut i32 = &raw mut x;
    let q: *const i32 = p.cast_const();
    unsafe { *q.cast_mut() = 5; }
    x
}

pub fn case_align_offset() -> bool {
    let x: [u8; 16] = [0; 16];
    let p: *const u8 = x.as_ptr();
    let n: usize = p.align_offset(8);
    n < 8 && (p as usize + n) % 8 == 0
}

pub fn case_is_aligned() -> bool {
    let x: [u32; 2] = [0; 2];
    let p: *const u32 = x.as_ptr();
    p.is_aligned() && !p.wrapping_byte_add(1).is_aligned()
}

pub fn case_byte_ops() -> u32 {
    let x: [u32; 3] = [1, 2, 3];
    let p: *const u32 = x.as_ptr();
    unsafe { let q: *const u32 = p.byte_add(8); *q + *q.byte_sub(4) + *p.byte_offset(4) + q.byte_offset_from(p) as u32 }
}

pub fn case_offset_from_unsigned() -> usize {
    let x: [u32; 3] = [1, 2, 3];
    let p: *const u32 = x.as_ptr();
    unsafe { p.add(2).offset_from_unsigned(p) }
}

pub fn case_map_addr() -> u8 {
    let x: [u8; 4] = [1, 2, 3, 4];
    let p: *const u8 = x.as_ptr();
    unsafe { *p.map_addr(|a: usize| a + 2) }
}

pub fn case_volatile() -> u32 {
    let mut x: u32 = 1;
    let p: *mut u32 = &raw mut x;
    unsafe { p.write_volatile(4); p.read_volatile() }
}

pub fn case_copy_methods() -> u32 {
    let a: [u32; 3] = [1, 2, 3];
    let mut b: [u32; 3] = [0; 3];
    unsafe {
        a.as_ptr().copy_to(b.as_mut_ptr(), 2);
        b.as_mut_ptr().add(2).copy_from_nonoverlapping(a.as_ptr(), 1);
    }
    b[0] * 100 + b[1] * 10 + b[2]
}

pub fn case_ptr_as_ref() -> i32 {
    let x: i32 = 4;
    let p: *const i32 = &x;
    let q: *const i32 = ptr::null();
    unsafe { *p.as_ref().unwrap() + if q.as_ref().is_none() { 1 } else { 0 } }
}

pub fn case_ptr_as_mut() -> i32 {
    let mut x: i32 = 4;
    let p: *mut i32 = &mut x;
    unsafe { if let Some(r) = p.as_mut() { *r += 1; } }
    x
}

pub fn case_from_ref() -> i32 {
    let mut x: i32 = 4;
    let p: *const i32 = ptr::from_ref(&x);
    let a: i32 = unsafe { *p };
    let q: *mut i32 = ptr::from_mut(&mut x);
    unsafe { *q = 6; }
    a + x
}

pub fn case_ptr_eq() -> bool {
    let x: [i32; 2] = [1, 1];
    ptr::eq(&x[0], &x[0]) && !ptr::eq(&x[0], &x[1])
}

pub fn case_addr_eq() -> bool {
    let x: [i32; 2] = [1, 1];
    ptr::addr_eq(&raw const x, &raw const x[0])
}

pub fn case_exposed() -> i32 {
    let mut x: i32 = 4;
    let n: usize = (&raw mut x).expose_provenance();
    let p: *mut i32 = ptr::with_exposed_provenance_mut::<i32>(n);
    unsafe { *p = 9; }
    x
}

pub fn case_dangling() -> usize {
    let p: *const u64 = ptr::dangling::<u64>();
    p.addr()
}

pub fn case_without_provenance() -> usize {
    let p: *const u8 = ptr::without_provenance::<u8>(17);
    p.addr()
}

pub fn case_write_bytes() -> u32 {
    let mut a: [u32; 2] = [1, 2];
    unsafe { ptr::write_bytes(a.as_mut_ptr(), 1, 1); a.as_mut_ptr().add(1).write_bytes(0, 1); }
    a[0] + a[1]
}

pub fn case_swap_nonoverlapping() -> u32 {
    let mut a: [u32; 4] = [1, 2, 3, 4];
    let p: *mut u32 = a.as_mut_ptr();
    unsafe { ptr::swap_nonoverlapping(p, p.add(2), 2); }
    a[0] * 1000 + a[1] * 100 + a[2] * 10 + a[3]
}

pub fn case_assume_init_read() -> i32 {
    let m: MaybeUninit<i32> = MaybeUninit::new(3);
    unsafe { m.assume_init_read() + m.assume_init() }
}

pub fn case_assume_init_drop() -> i32 {
    let mut m: MaybeUninit<Box<i32>> = MaybeUninit::uninit();
    m.write(Box::new(3));
    unsafe { let n: i32 = **m.assume_init_ref(); m.assume_init_drop(); n }
}

pub fn case_uninit_array() -> i32 {
    let mut a: [MaybeUninit<i32>; 3] = [const { MaybeUninit::uninit() }; 3];
    let mut i: usize = 0;
    while i < 3 { a[i].write(i as i32); i += 1; }
    let b: [i32; 3] = unsafe { mem::transmute(a) };
    b[0] + b[1] + b[2]
}

pub fn case_get_unchecked() -> i32 {
    let mut a: [i32; 3] = [1, 2, 3];
    unsafe { *a.get_unchecked_mut(1) = 8; *a.get_unchecked(1) + *a.get_unchecked(2) }
}

pub fn case_ptr_range() -> i32 {
    let a: [i32; 3] = [1, 2, 3];
    let r: std::ops::Range<*const i32> = a.as_ptr_range();
    let mut p: *const i32 = r.start;
    let mut s: i32 = 0;
    while p != r.end { unsafe { s += *p; p = p.add(1); } }
    s
}

pub fn case_vec_leak() -> i32 {
    let v: Vec<i32> = vec![1, 2, 3];
    let s: &'static mut [i32] = v.leak();
    s[0] = 5;
    let r: i32 = s[0] + s[2];
    unsafe { drop(Vec::from_raw_parts(s.as_mut_ptr(), 3, 3)); }
    r
}

pub fn case_vec_into_boxed() -> usize {
    let v: Vec<i32> = vec![1, 2, 3];
    let b: Box<[i32]> = v.into_boxed_slice();
    let p: *mut [i32] = Box::into_raw(b);
    unsafe { let c: Box<[i32]> = Box::from_raw(p); c.len() }
}

pub fn case_needs_drop() -> bool { mem::needs_drop::<Box<i32>>() && !mem::needs_drop::<i32>() }

pub fn case_size_of_val() -> usize {
    let a: [u16; 3] = [1, 2, 3];
    let s: &[u16] = &a[1..];
    mem::size_of_val(s) + mem::align_of_val(&a) + mem::size_of_val(&a)
}

pub fn case_transmute_copy() -> u8 {
    let x: u32 = 0x01020304;
    unsafe { mem::transmute_copy::<u32, u8>(&x) }
}

pub fn case_layout_methods() -> usize {
    let l: Layout = Layout::new::<(u8, u32)>();
    let m: Layout = Layout::for_value(&5u16);
    let (n, o) = Layout::new::<u8>().extend(Layout::new::<u32>()).unwrap();
    l.size() * 1000 + m.align() * 100 + n.pad_to_align().size() * 10 + o
}

pub fn case_layout_error() -> bool { Layout::from_size_align(8, 3).is_err() && Layout::from_size_align(8, 4).is_ok() }

pub fn case_alloc_array() -> u32 {
    unsafe {
        let l: Layout = Layout::array::<u32>(3).unwrap();
        let p: *mut u32 = alloc::alloc(l) as *mut u32;
        if p.is_null() { alloc::handle_alloc_error(l); }
        let mut i: usize = 0;
        while i < 3 { p.add(i).write(i as u32 + 1); i += 1; }
        let p: *mut u32 = alloc::realloc(p as *mut u8, l, 24) as *mut u32;
        p.add(5).write(9);
        let s: u32 = *p.add(2) + *p.add(5);
        alloc::dealloc(p as *mut u8, Layout::array::<u32>(6).unwrap());
        s
    }
}

pub fn case_unwrap_unchecked() -> i32 {
    let x: Option<i32> = Some(4);
    let y: Result<i32, u8> = Ok(5);
    unsafe { x.unwrap_unchecked() + y.unwrap_unchecked() }
}

pub fn case_unchecked_math() -> i32 { unsafe { 3i32.unchecked_add(4).unchecked_mul(2).unchecked_sub(1) } }

pub fn case_assert_unchecked() -> i32 { let x: i32 = 3; unsafe { std::hint::assert_unchecked(x == 3); } x }

pub fn case_black_box() -> i32 { std::hint::black_box(7) }

pub fn case_utf8_unchecked() -> usize {
    let b: [u8; 2] = [104, 105];
    let s: &str = unsafe { std::str::from_utf8_unchecked(&b) };
    s.len()
}

pub fn case_unsafe_cell() -> i32 {
    let mut c: UnsafeCell<i32> = UnsafeCell::new(1);
    unsafe { *c.get() = 2; }
    *c.get_mut() += 1;
    c.into_inner()
}

pub fn case_rc_counts() -> usize {
    let r: Rc<i32> = Rc::new(1);
    let p: *const i32 = Rc::into_raw(r);
    unsafe {
        Rc::increment_strong_count(p);
        let r: Rc<i32> = Rc::from_raw(p);
        let n: usize = Rc::strong_count(&r);
        Rc::decrement_strong_count(p);
        n * 10 + Rc::strong_count(&r)
    }
}

pub fn case_extern_c() -> i32 {
    extern "C" fn f(x: i32) -> i32 { x + 1 }
    let g: extern "C" fn(i32) -> i32 = f;
    g(3)
}

pub fn case_fn_pointer_cast() -> i32 {
    fn f(x: i32) -> i32 { x + 1 }
    let p: *const () = f as *const ();
    let g: fn(i32) -> i32 = unsafe { mem::transmute(p) };
    g(3)
}

pub fn case_vec_raw_parts_round() -> i32 {
    let mut v: ManuallyDrop<Vec<i32>> = ManuallyDrop::new(vec![1, 2, 3]);
    let (p, n, c) = (v.as_mut_ptr(), v.len(), v.capacity());
    unsafe { let mut w: Vec<i32> = Vec::from_raw_parts(p, n, c); w.push(4); w[0] + w[3] }
}

pub fn case_cell_as_ptr() -> i32 {
    let c: Cell<i32> = Cell::new(1);
    unsafe { *c.as_ptr() = 5; }
    c.get()
}

pub fn case_option_box_niche() -> bool {
    let b: Option<Box<i32>> = None;
    let n: usize = unsafe { mem::transmute(b) };
    n == 0 && mem::size_of::<Option<NonNull<u8>>>() == 8
}
