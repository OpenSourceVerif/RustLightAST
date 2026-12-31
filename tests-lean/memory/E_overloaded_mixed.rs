// Places behind overloaded operators, with other accesses in between
use std::cell::{Cell, RefCell};

use std::mem::ManuallyDrop;

use std::rc::Rc;

// expect: u32 8
pub fn case_as_mut_ptr_stays() -> u32 {
    let mut v: Vec<u32> = vec![1, 2];
    let q: *mut u32 = v.as_mut_ptr();
    unsafe { *q = 5; }
    let x: u32 = v[1];
    v[1] = 7;
    unsafe { *q = 6; }
    x + v[0]
}

// expect: u32 3
pub fn case_slice_range_between() -> u32 {
    let mut v: [u32; 3] = [1, 2, 3];
    let q: *mut u32 = &raw mut v[0];
    unsafe { *q = 5; }
    let r: *mut u32 = &raw mut *q;
    let x: *mut u32 = &raw mut v[1..][0];
    unsafe { *x = 4; *r = 6; let p: *mut u32 = &raw mut (&mut v)[0]; *p = 3; *r }
}

// expect: u32 10
pub fn case_array_element() -> u32 {
    let mut v: [u32; 3] = [1, 2, 3];
    let q: *mut u32 = &raw mut v[0];
    unsafe { *q = 5; }
    v[1] = 4;
    unsafe { *q = 6; }
    v[0] + v[1]
}

// expect: u32 6
pub fn case_cells_in_vec() -> u32 {
    let v: Vec<Cell<u32>> = vec![Cell::new(1), Cell::new(2)];
    let q: *const Cell<u32> = &raw const v[0];
    v[0].set(3);
    v[1].set(3);
    unsafe { (*q).get() + v[1].get() }
}

// expect: u32 3
pub fn case_guard_shared() -> u32 {
    let c: RefCell<u32> = RefCell::new(3);
    let g: std::cell::Ref<'_, u32> = c.borrow();
    let q: *const u32 = &raw const *g;
    let h: std::cell::Ref<'_, u32> = c.borrow();
    unsafe { let _x: u32 = *h; *q }
}

// expect: u32 9
pub fn case_guard_written_through() -> u32 {
    let c: RefCell<(u32, u32)> = RefCell::new((3, 4));
    let mut g: std::cell::RefMut<'_, (u32, u32)> = c.borrow_mut();
    let q: *mut u32 = &raw mut g.0;
    unsafe { *q = 5; }
    g.0 + g.1
}

// expect: u32 5
pub fn case_manual_field() -> u32 {
    let mut m: ManuallyDrop<(u32, u32)> = ManuallyDrop::new((1, 2));
    let q: *mut u32 = &raw mut m.0;
    unsafe { *q = 3; }
    m.0 + m.1
}

// expect: u32 5
pub fn case_rc_as_ptr() -> u32 {
    let r: Rc<Cell<u32>> = Rc::new(Cell::new(1));
    let q: *const Cell<u32> = Rc::as_ptr(&r);
    r.set(2);
    unsafe { (*q).set(5); }
    r.get()
}

// expect: u32 6
pub fn case_len_is_no_access() -> u32 {
    let mut v: Vec<u32> = vec![2, 1];
    let q: *mut u32 = &raw mut v[0];
    unsafe { *q = 5; }
    let n: usize = v.len();
    unsafe { *q = 4; }
    v[0] + n as u32
}

// expect: u32 3
pub fn case_push_after() -> u32 {
    let mut v: Vec<u32> = Vec::with_capacity(4);
    v.push(1);
    let q: *mut u32 = &raw mut v[0];
    unsafe { *q = 5; }
    v.push(2);
    unsafe { *q = 1; }
    v[0] + v[1]
}

// expect: u32 9
pub fn case_nested() -> u32 {
    let mut v: Vec<Vec<u32>> = vec![vec![1, 2], vec![3]];
    let q: *mut u32 = &raw mut v[0][1];
    v[1][0] = 4;
    unsafe { *q = 5; }
    v[0][1] + v[1][0]
}

// expect: u32 2
pub fn case_swap_elements_once() -> u32 {
    let mut v: Vec<u32> = vec![1, 2];
    let a: *mut u32 = &raw mut v[0];
    let b: *mut u32 = &raw mut v[1];
    unsafe {
        let x: u32 = *a;
        *a = *b;
        *b = x;
    }
    v[0]
}

// expect: u32 7
pub fn case_scrutinee() -> u32 {
    let mut v: Vec<Option<u32>> = vec![Some(1), None];
    match v[0] { Some(ref mut x) => { *x = 5; } None => {} }
    if let Some(ref mut x) = v[0] { *x += 2; }
    match v[0] { Some(x) => x, None => 0 }
}

// expect: u32 11
pub fn case_callbacks() -> u32 {
    let n: Cell<u32> = Cell::new(0);
    let mut v: Vec<Box<dyn Fn(u32) -> u32>> = Vec::new();
    v.push(Box::new(|x: u32| x + 1));
    v.push(Box::new(move |x: u32| { n.set(n.get() + x); n.get() }));
    let a: u32 = v[0](2);
    let b: u32 = v[1](3);
    a + b + v[1](2)
}

// expect: u32 4
pub fn case_string() -> u32 {
    let s: String = String::from("hello");
    let t: &str = &s[1..3];
    let q: *const u8 = s.as_ptr();
    unsafe { (*q == 104) as u32 * 2 + t.len() as u32 }
}
