// Values that only come from bytes are dropped and cloned as those that were built
use std::mem::MaybeUninit;

static mut N: u32 = 0;

#[repr(C)]
struct E { x: u32 }

impl Drop for E { fn drop(&mut self) { unsafe { N += self.x; } } }

#[repr(C)]
struct S { a: u32, e: E }

#[repr(C)]
struct T { b: Box<E>, c: u32 }

#[derive(Clone)]
struct K { e: C }

struct C { x: u32 }

impl Clone for C { fn clone(&self) -> C { C { x: self.x + 1 } } }

// expect: u32 5
pub fn case_struct_from_bytes() -> u32 {
    unsafe {
        N = 0;
        let mut m: MaybeUninit<S> = MaybeUninit::uninit();
        let p: *mut u32 = m.as_mut_ptr() as *mut u32;
        p.write(3);
        p.add(1).write(5);
        drop(m.assume_init());
        N
    }
}

// expect: u32 7
pub fn case_drop_in_place_from_bytes() -> u32 {
    unsafe {
        N = 0;
        let mut m: [u32; 2] = [1, 7];
        std::ptr::drop_in_place(m.as_mut_ptr() as *mut S);
        N
    }
}

// expect: u32 9
pub fn case_box_from_bytes() -> u32 {
    unsafe {
        N = 0;
        let mut m: MaybeUninit<T> = MaybeUninit::uninit();
        let p: *mut *mut u32 = m.as_mut_ptr() as *mut *mut u32;
        p.write(Box::into_raw(Box::new(9)));
        *(p as *mut u32).add(2) = 1;
        drop(m.assume_init());
        N
    }
}

// expect: u32 6
pub fn case_vec_from_bytes() -> u32 {
    unsafe {
        N = 0;
        let mut v: std::mem::ManuallyDrop<Vec<u32>> = std::mem::ManuallyDrop::new(vec![1, 2, 3]);
        let w: Vec<E> = Vec::from_raw_parts(v.as_mut_ptr() as *mut E, 3, v.capacity());
        drop(w);
        N
    }
}

// expect: u32 6
pub fn case_clone_from_bytes() -> u32 {
    let k: K = unsafe { std::mem::transmute::<u32, K>(5) };
    k.clone().e.x
}
