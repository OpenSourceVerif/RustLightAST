// The functions of an `Rc` that use its counters read the value: a `&mut` to it may not write any more.

use std::rc::Rc;

// expect: ub alias
pub fn case_strong_count() -> u64 {
    unsafe {
        let a: Rc<u32> = Rc::new(1);
        let r: &mut u32 = &mut *(Rc::as_ptr(&a) as *mut u32);
        *r = 2;
        let n = Rc::strong_count(&a) as u64;
        *r = 3;
        n + *a as u64
    }
}

// expect: ub alias
pub fn case_weak_count() -> u64 {
    unsafe {
        let a: Rc<u32> = Rc::new(1);
        let r: &mut u32 = &mut *(Rc::as_ptr(&a) as *mut u32);
        *r = 2;
        let n = Rc::weak_count(&a) as u64;
        *r = 3;
        n + *a as u64
    }
}

// expect: ub alias
pub fn case_clone() -> u64 {
    unsafe {
        let a: Rc<u32> = Rc::new(1);
        let r: &mut u32 = &mut *(Rc::as_ptr(&a) as *mut u32);
        *r = 2;
        let b = Rc::clone(&a);
        *r = 3;
        *b as u64
    }
}

// expect: ub alias
pub fn case_downgrade() -> u64 {
    unsafe {
        let a: Rc<u32> = Rc::new(1);
        let r: &mut u32 = &mut *(Rc::as_ptr(&a) as *mut u32);
        *r = 2;
        let b = Rc::downgrade(&a);
        *r = 3;
        *a as u64
    }
}

// expect: ub alias
pub fn case_drop() -> u64 {
    unsafe {
        let a: Rc<u32> = Rc::new(1);
        let b = a.clone();
        let r: &mut u32 = &mut *(Rc::as_ptr(&a) as *mut u32);
        *r = 2;
        drop(b);
        *r = 3;
        *a as u64
    }
}

// expect: ub alias
pub fn case_get_mut() -> u64 {
    unsafe {
        let mut a: Rc<u32> = Rc::new(1);
        let b = a.clone();
        let r: &mut u32 = &mut *(Rc::as_ptr(&a) as *mut u32);
        *r = 2;
        let n = Rc::get_mut(&mut a).is_none() as u64;
        *r = 3;
        n + *a as u64
    }
}

// expect: ub alias
pub fn case_try_unwrap() -> u64 {
    unsafe {
        let a: Rc<u32> = Rc::new(1);
        let b = a.clone();
        let r: &mut u32 = &mut *(Rc::as_ptr(&a) as *mut u32);
        *r = 2;
        let n = Rc::try_unwrap(a).is_err() as u64;
        *r = 3;
        n + *b as u64
    }
}

// expect: ub alias
pub fn case_increment() -> u64 {
    unsafe {
        let a: Rc<u32> = Rc::new(1);
        let p = Rc::as_ptr(&a);
        let r: &mut u32 = &mut *(p as *mut u32);
        *r = 2;
        Rc::increment_strong_count(p);
        *r = 3;
        Rc::decrement_strong_count(p);
        *a as u64
    }
}

// expect: ub alias
pub fn case_part() -> u64 {
    unsafe {
        let a: Rc<(u32, [u16; 3])> = Rc::new((1, [2; 3]));
        let r: &mut u16 = &mut (*(Rc::as_ptr(&a) as *mut (u32, [u16; 3]))).1[1];
        *r = 2;
        let n = Rc::strong_count(&a) as u64;
        *r = 3;
        n + a.1[1] as u64
    }
}

// expect: ub alias
pub fn case_slice() -> u64 {
    unsafe {
        let a: Rc<[u32]> = Rc::from(vec![1u32, 2]);
        let r: &mut u32 = &mut *(Rc::as_ptr(&a) as *mut u32);
        *r = 2;
        let n = Rc::strong_count(&a) as u64;
        *r = 3;
        n + a[0] as u64
    }
}
