// The functions of `NonNull`, and references that become slices.
use std::mem::{MaybeUninit};
use std::ptr::{NonNull};

pub fn case_nonnull_add() -> i32 {
    let mut a: [i32; 4] = [1, 2, 3, 4];
    let p: NonNull<i32> = NonNull::new(a.as_mut_ptr()).unwrap();
    unsafe { let q: NonNull<i32> = p.add(2); q.write(9); q.read() + p.read() + q.sub(1).read() + p.offset(3).read() }
}

pub fn case_nonnull_offset_from() -> isize {
    let mut a: [i32; 4] = [1, 2, 3, 4];
    let p: NonNull<i32> = NonNull::from(&mut a).cast::<i32>();
    unsafe { p.add(3).offset_from(p) }
}

pub fn case_nonnull_slice() -> usize {
    let mut a: [i32; 4] = [1, 2, 3, 4];
    let p: NonNull<[i32]> = NonNull::slice_from_raw_parts(NonNull::from(&mut a).cast::<i32>(), 3);
    unsafe { p.as_ref().len() + p.len() }
}

pub fn case_nonnull_from_ref() -> i32 {
    let x: i32 = 5;
    let p: NonNull<i32> = NonNull::from_ref(&x);
    unsafe { *p.as_ref() }
}

pub fn case_nonnull_copy() -> i32 {
    let a: [i32; 2] = [1, 2];
    let mut b: [i32; 2] = [0, 0];
    let p: NonNull<i32> = NonNull::from(&a).cast::<i32>();
    let q: NonNull<i32> = NonNull::from(&mut b).cast::<i32>();
    unsafe { p.copy_to(q, 2); }
    b[0] + b[1]
}

pub fn case_nonnull_swap_replace() -> i32 {
    let mut x: i32 = 1;
    let mut y: i32 = 2;
    let p: NonNull<i32> = NonNull::from(&mut x);
    let q: NonNull<i32> = NonNull::from(&mut y);
    unsafe { p.swap(q); let old: i32 = p.replace(7); old * 10 + p.read() }
}

pub fn case_nonnull_drop() -> i32 {
    let mut m: MaybeUninit<Box<i32>> = MaybeUninit::new(Box::new(1));
    let p: NonNull<Box<i32>> = NonNull::new(m.as_mut_ptr()).unwrap();
    unsafe { p.drop_in_place(); }
    1
}

pub fn case_nonnull_byte_add() -> u8 {
    let x: [u16; 2] = [1, 0x0203];
    let p: NonNull<u16> = NonNull::from(&x).cast::<u16>();
    unsafe { p.byte_add(2).cast::<u8>().read() }
}

pub fn case_slice_from_ref() -> usize {
    let x: i32 = 5;
    let s: &[i32] = std::slice::from_ref(&x);
    s.len() + s[0] as usize
}

pub fn case_slice_from_mut() -> i32 {
    let mut x: i32 = 5;
    let s: &mut [i32] = std::slice::from_mut(&mut x);
    s[0] = 6;
    x
}

pub fn case_box_new_uninit() -> i32 {
    let mut b: Box<MaybeUninit<i32>> = Box::new_uninit();
    b.write(4);
    let c: Box<i32> = unsafe { b.assume_init() };
    *c
}
