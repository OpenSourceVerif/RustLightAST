// A function of the library gets a `&mut` or a box to a cell: a write by others ends what it made from it
use std::cell::Cell;

use std::mem::{ManuallyDrop, MaybeUninit};

use std::ptr::NonNull;

fn id(r: &mut [Cell<u32>]) -> &mut [Cell<u32>] { r }

// expect: ub alias
pub fn case_split() -> u32 {
    let mut x: [u32; 2] = [1, 2];
    let p: *mut u32 = &raw mut x as *mut u32;
    unsafe {
        let r: &mut [Cell<u32>] = std::slice::from_raw_parts_mut(p as *mut Cell<u32>, 2);
        let (_a, b): (&mut [Cell<u32>], &mut [Cell<u32>]) = r.split_at_mut(1);
        let q: *mut u32 = &raw mut *b as *mut u32;
        *p.add(1) = 5;
        *q
    }
}

// expect: ub alias
pub fn case_as_mut_ptr() -> u32 {
    let mut x: [u32; 2] = [1, 2];
    let p: *mut u32 = &raw mut x as *mut u32;
    unsafe {
        let r: &mut [Cell<u32>] = std::slice::from_raw_parts_mut(p as *mut Cell<u32>, 2);
        let q: *mut u32 = r.as_mut_ptr() as *mut u32;
        *p = 5;
        *q
    }
}

// expect: ub alias
pub fn case_range() -> u32 {
    let mut x: [u32; 2] = [1, 2];
    let p: *mut u32 = &raw mut x as *mut u32;
    unsafe {
        let r: &mut [Cell<u32>] = std::slice::from_raw_parts_mut(p as *mut Cell<u32>, 2);
        let q: *mut u32 = &raw mut r[1..] as *mut u32;
        *p.add(1) = 5;
        *q
    }
}

// expect: ub alias
pub fn case_non_null_from() -> u32 {
    let mut x: u32 = 1;
    let p: *mut u32 = &raw mut x;
    unsafe {
        let n: NonNull<Cell<u32>> = NonNull::from(&mut *(p as *mut Cell<u32>));
        *p = 5;
        *(n.as_ptr() as *mut u32)
    }
}

// expect: ub alias
pub fn case_vec_slice() -> u32 {
    let mut v: Vec<Cell<u32>> = vec![Cell::new(1)];
    let p: *mut Cell<u32> = v.as_mut_ptr();
    let q: *mut Cell<u32> = &raw mut v[0];
    unsafe {
        *(p as *mut u32) = 5;
        *(q as *mut u32)
    }
}

// expect: ub alias
pub fn case_maybe_as_mut_ptr() -> u32 {
    let mut x: MaybeUninit<Cell<u32>> = MaybeUninit::new(Cell::new(1));
    let p: *mut MaybeUninit<Cell<u32>> = &raw mut x;
    unsafe {
        let r: &mut MaybeUninit<Cell<u32>> = &mut *p;
        let q: *mut Cell<u32> = r.as_mut_ptr();
        *(p as *mut u32) = 5;
        *(q as *mut u32)
    }
}

// expect: ub alias
pub fn case_maybe_assume_mut() -> u32 {
    let mut x: MaybeUninit<Cell<u32>> = MaybeUninit::new(Cell::new(1));
    let p: *mut MaybeUninit<Cell<u32>> = &raw mut x;
    unsafe {
        let r: &mut MaybeUninit<Cell<u32>> = &mut *p;
        let q: *mut Cell<u32> = &raw mut *r.assume_init_mut();
        *(p as *mut u32) = 5;
        *(q as *mut u32)
    }
}

// expect: ub alias
pub fn case_manual_deref_mut() -> u32 {
    let mut x: ManuallyDrop<Cell<u32>> = ManuallyDrop::new(Cell::new(1));
    let p: *mut ManuallyDrop<Cell<u32>> = &raw mut x;
    unsafe {
        let r: &mut ManuallyDrop<Cell<u32>> = &mut *p;
        let q: *mut Cell<u32> = &raw mut **r;
        *(p as *mut u32) = 5;
        *(q as *mut u32)
    }
}

// expect: ub alias
pub fn case_box_leak() -> u32 {
    let b: Box<Cell<u32>> = Box::new(Cell::new(1));
    let q: *mut Cell<u32> = Box::into_raw(b);
    unsafe {
        let r: &mut Cell<u32> = Box::leak(Box::from_raw(q));
        let w: *mut u32 = &raw mut *r as *mut u32;
        *(q as *mut u32) = 5;
        *w
    }
}

// expect: ub alias
pub fn case_box_into_raw() -> u32 {
    let q: *mut Cell<u32> = Box::into_raw(Box::new(Cell::new(1)));
    unsafe {
        let w: *mut Cell<u32> = Box::into_raw(Box::from_raw(q));
        *(q as *mut u32) = 5;
        *(w as *mut u32)
    }
}

// expect: ub alias
pub fn case_box_deref() -> u32 {
    let q: *mut Cell<u32> = Box::into_raw(Box::new(Cell::new(1)));
    unsafe {
        let mut b: ManuallyDrop<Box<Cell<u32>>> = ManuallyDrop::new(Box::from_raw(q));
        let w: *mut Cell<u32> = &raw mut **b;
        *(q as *mut u32) = 5;
        *(w as *mut u32)
    }
}

// expect: ub alias
pub fn case_own_function() -> u32 {
    let mut x: [u32; 2] = [1, 2];
    let p: *mut u32 = &raw mut x as *mut u32;
    unsafe {
        let r: &mut [Cell<u32>] = id(std::slice::from_raw_parts_mut(p as *mut Cell<u32>, 2));
        let q: *mut u32 = &raw mut *r as *mut u32;
        *p = 5;
        *q
    }
}
