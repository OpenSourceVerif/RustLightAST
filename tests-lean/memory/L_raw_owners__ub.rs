// A `Vec` or an `Rc` has the pointer that it was made from, with its rights
use std::alloc::{alloc, Layout};

use std::mem::{self, MaybeUninit, ManuallyDrop};

use std::rc::Rc;

// expect: ub alias
pub fn case_vec_of_a_dead_pointer() -> u32 {
    unsafe {
        let p: *mut u32 = alloc(Layout::array::<u32>(2).unwrap()) as *mut u32;
        p.write(1);
        p.add(1).write(2);
        let r: *mut u32 = &raw mut *(&mut *(p as *mut [u32; 2])) as *mut u32;
        let v: Vec<u32> = Vec::from_raw_parts(r, 2, 2);
        *p = 5;
        v[0] + v[1]
    }
}

// expect: ub alias
pub fn case_vec_of_a_shared_reference() -> u32 {
    let v: ManuallyDrop<Vec<u32>> = ManuallyDrop::new(vec![1, 2]);
    let r: &[u32] = &v[..];
    let mut w: ManuallyDrop<Vec<u32>> = ManuallyDrop::new(unsafe { Vec::from_raw_parts(r.as_ptr() as *mut u32, 2, 2) });
    w[0] = 3;
    w[0]
}

// expect: ub alias
pub fn case_vec_of_a_shared_reference_freed() -> u32 {
    let v: ManuallyDrop<Vec<u32>> = ManuallyDrop::new(vec![1, 2]);
    let r: &[u32] = &v[..];
    let w: Vec<u32> = unsafe { Vec::from_raw_parts(r.as_ptr() as *mut u32, 2, 2) };
    w[0] + w[1]
}

// expect: ub alias
pub fn case_rc_from_reference() -> u32 {
    let a: Rc<u32> = Rc::new(1);
    let r: &u32 = &*a;
    unsafe { let b: Rc<u32> = Rc::from_raw(r); mem::forget(Rc::clone(&b)); mem::forget(b); }
    *a
}

// expect: ub free
pub fn case_vec_wrong_capacity() -> u32 {
    let mut v: ManuallyDrop<Vec<u32>> = ManuallyDrop::new(vec![1, 2, 3]);
    let w: Vec<u32> = unsafe { Vec::from_raw_parts(v.as_mut_ptr(), 2, 2) };
    w[0]
}

// expect: ub free
pub fn case_vec_part_of_block_freed() -> u32 {
    let mut v: ManuallyDrop<Vec<u32>> = ManuallyDrop::new(vec![1, 2, 3]);
    let w: Vec<u32> = unsafe { Vec::from_raw_parts(v.as_mut_ptr().add(1), 2, 2) };
    w[0] + w[1]
}

// expect: ub free
pub fn case_vec_other_align() -> u32 {
    let mut v: ManuallyDrop<Vec<u32>> = ManuallyDrop::new(vec![1, 2, 3]);
    let w: Vec<u16> = unsafe { Vec::from_raw_parts(v.as_mut_ptr() as *mut u16, 6, 6) };
    w[0] as u32
}

// expect: ub free
pub fn case_vec_on_stack_freed() -> u32 {
    let mut a: [u32; 3] = [1, 2, 3];
    let w: Vec<u32> = unsafe { Vec::from_raw_parts(a.as_mut_ptr(), 3, 3) };
    w[0] + w[1] + w[2]
}

// expect: ub free
pub fn case_vec_wrong_capacity_grows() -> u32 {
    let mut v: ManuallyDrop<Vec<u32>> = ManuallyDrop::new(vec![1, 2, 3]);
    let mut w: Vec<u32> = unsafe { Vec::from_raw_parts(v.as_mut_ptr(), 2, 2) };
    w.push(5);
    w[2]
}
