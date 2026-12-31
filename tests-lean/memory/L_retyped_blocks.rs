// A block gets an owner of another type: `from_raw_parts` and `from_raw` with a cast pointer
use std::alloc::{alloc, dealloc, Layout};

use std::mem::{self, MaybeUninit, ManuallyDrop};

use std::rc::Rc;

#[repr(C)]
#[derive(Clone, Copy)]
struct P { a: u32, b: u32 }

#[repr(C)]
#[derive(Clone, Copy)]
struct Q { a: u32, b: [u16; 2] }

#[repr(transparent)]
struct W(u32);

// expect: u32 6
pub fn case_vec_from_block_after_borrow() -> u32 {
    unsafe {
        let p: *mut u32 = alloc(Layout::array::<u32>(3).unwrap()) as *mut u32;
        p.write(1);
        let r: &mut u32 = &mut *p;
        *r += 0;
        p.add(1).write(2);
        *(&mut *p.add(2)) = 3;
        let v: Vec<u32> = Vec::from_raw_parts(p, 3, 3);
        v[0] + v[1] + v[2]
    }
}

// expect: u32 6
pub fn case_vec_from_block_with_slice() -> u32 {
    unsafe {
        let p: *mut u32 = alloc(Layout::array::<u32>(3).unwrap()) as *mut u32;
        let s: &mut [MaybeUninit<u32>] = std::slice::from_raw_parts_mut(p as *mut MaybeUninit<u32>, 3);
        s[0].write(1);
        s[1].write(2);
        s[2].write(3);
        let v: Vec<u32> = Vec::from_raw_parts(p, 3, 3);
        v[0] + v[1] + v[2]
    }
}

// expect: u32 8
pub fn case_vec_kept_reference_used_first() -> u32 {
    unsafe {
        let p: *mut u32 = alloc(Layout::array::<u32>(2).unwrap()) as *mut u32;
        p.write(1);
        p.add(1).write(1);
        let r: *mut u32 = &raw mut *(&mut *p.add(1));
        *r = 5;
        let v: Vec<u32> = Vec::from_raw_parts(p, 2, 2);
        let x: u32 = *r;
        *r = 3;
        x + v[1]
    }
}

// expect: u32 4
pub fn case_vec_of_other_type() -> u32 {
    let v: Vec<u32> = vec![1, 2];
    let mut v: ManuallyDrop<Vec<u32>> = ManuallyDrop::new(v);
    let (p, n, c): (*mut u32, usize, usize) = (v.as_mut_ptr(), v.len(), v.capacity());
    let w: Vec<i32> = unsafe { Vec::from_raw_parts(p as *mut i32, n, c) };
    (w[0] + w[1] + 1) as u32
}

// expect: u32 4
pub fn case_vec_of_uninit() -> u32 {
    let mut v: Vec<MaybeUninit<u32>> = Vec::with_capacity(2);
    unsafe { v.set_len(2); }
    v[0].write(1);
    v[1].write(3);
    let mut v: ManuallyDrop<Vec<MaybeUninit<u32>>> = ManuallyDrop::new(v);
    let w: Vec<u32> = unsafe { Vec::from_raw_parts(v.as_mut_ptr() as *mut u32, 2, 2) };
    w[0] + w[1]
}

// expect: u32 6
pub fn case_vec_of_structs() -> u32 {
    let mut v: Vec<P> = vec![P { a: 1, b: 2 }, P { a: 3, b: 0x40003 }];
    v[0].a = 2;
    let r: *mut u32 = &raw mut v[1].b;
    unsafe { *r += 0; }
    let mut v: ManuallyDrop<Vec<P>> = ManuallyDrop::new(v);
    let w: Vec<Q> = unsafe { Vec::from_raw_parts(v.as_mut_ptr() as *mut Q, 2, v.capacity()) };
    w[0].a + w[1].b[1] as u32
}

// expect: u32 9
pub fn case_box_of_other_type() -> u32 {
    let b: Box<u32> = Box::new(9);
    let b: Box<[u32; 1]> = unsafe { Box::from_raw(Box::into_raw(b) as *mut u8 as *mut [u32; 1]) };
    b[0]
}

// expect: u32 3
pub fn case_rc_by_raw() -> u32 {
    let mut b: Rc<MaybeUninit<u32>> = Rc::new(MaybeUninit::uninit());
    Rc::get_mut(&mut b).unwrap().write(3);
    let c: Rc<u32> = unsafe { Rc::from_raw(Rc::into_raw(b) as *const u32) };
    *c
}

// expect: u32 7
pub fn case_rc_transparent() -> u32 {
    let b: Rc<u32> = Rc::new(5);
    let k: Rc<u32> = Rc::clone(&b);
    let c: Rc<W> = unsafe { mem::transmute(b) };
    c.0 + Rc::strong_count(&k) as u32
}

// expect: u32 7
pub fn case_vec_transmute() -> u32 {
    let b: Vec<u32> = vec![5, 2];
    let c: Vec<W> = unsafe { mem::transmute(b) };
    c[0].0 + c[1].0
}

// expect: u32 4
pub fn case_rc_two_owners() -> u32 {
    let b: Rc<u32> = Rc::new(1);
    let k: Rc<u32> = Rc::clone(&b);
    let c: Rc<i32> = unsafe { Rc::from_raw(Rc::into_raw(b) as *const i32) };
    *k + *c as u32 + Rc::strong_count(&k) as u32
}

// expect: u32 1
pub fn case_dealloc() -> u32 {
    unsafe {
        let l: Layout = Layout::array::<u32>(3).unwrap();
        let p: *mut u32 = alloc(l) as *mut u32;
        *(&mut *p) = 1;
        let x: u32 = *p;
        dealloc(p as *mut u8, l);
        x
    }
}
