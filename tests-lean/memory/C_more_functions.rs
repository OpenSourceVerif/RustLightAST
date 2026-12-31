// Small functions of cells, counted boxes, pointers and `Option`.
use std::cell::{Cell, RefCell};
use std::ptr::NonNull;
use std::rc::Rc;
use std::sync::atomic::{AtomicBool, Ordering};

pub fn case_cell_update() -> u32 {
    let c = Cell::new(3u32);
    c.update(|x| x * 2 + 1);
    c.get()
}

pub fn case_ref_cell_swap() -> (u32, u32) {
    let (a, b) = (RefCell::new(Box::new(1u32)), RefCell::new(Box::new(2)));
    a.swap(&b);
    let r = (**a.borrow(), **b.borrow());
    r
}

pub fn case_ref_cell_swap_with_itself() {
    let a = RefCell::new(1u32);
    a.swap(&a);
}

pub fn case_unwrap_or_clone() -> (u32, u32, usize) {
    let a = Rc::new(Box::new(5u32));
    let b = a.clone();
    let x = Rc::unwrap_or_clone(b);
    let n = Rc::strong_count(&a);
    let y = Rc::unwrap_or_clone(a);
    (*x, *y, n)
}

pub fn case_rc_new_zeroed() -> (u32, u64) {
    unsafe {
        let a: Rc<(u8, u32)> = Rc::<(u8, u32)>::new_zeroed().assume_init();
        let b: Rc<[u64]> = Rc::<[u64]>::new_zeroed_slice(3).assume_init();
        (a.1 + a.0 as u32, b[2] + b.len() as u64)
    }
}

pub fn case_non_null() -> (usize, usize, isize, bool) {
    let mut a = [1u32, 2, 3];
    let p = NonNull::new(a.as_mut_ptr()).unwrap();
    unsafe {
        let q = p.add(2);
        let s = NonNull::slice_from_raw_parts(p, 0);
        (q.offset_from_unsigned(p), p.align_offset(4), q.byte_offset(-4).byte_offset_from(p), s.is_empty())
    }
}

pub fn case_raw_slice_is_empty() -> (bool, bool) {
    let p: *const [u8] = std::ptr::slice_from_raw_parts(std::ptr::null(), 0);
    let q: *mut [u8] = std::ptr::slice_from_raw_parts_mut(std::ptr::null_mut(), 5);
    (p.is_empty(), q.is_empty())
}

pub fn case_fetch_not() -> (bool, bool) {
    let b = AtomicBool::new(true);
    let old = b.fetch_not(Ordering::SeqCst);
    (old, b.load(Ordering::SeqCst))
}

pub fn case_option_as_slice() -> (u32, usize) {
    let mut x = Some(4u32);
    x.as_mut_slice()[0] += 1;
    let none: Option<u32> = None;
    (x.as_slice()[0], none.as_slice().len())
}

pub fn case_option_or_insert() -> (u32, u32) {
    let mut x: Option<Box<u32>> = None;
    **x.get_or_insert_with(|| Box::new(1)) += 1;
    **x.get_or_insert(Box::new(9)) += 1;
    let taken = x.take_if(|b| **b == 3).unwrap();
    (*taken, x.is_none() as u32)
}

pub fn case_option_moves() -> (u32, u32, u32) {
    let b = Box::new(2u32);
    let r = Some(&b).cloned().filter(|x| **x == 2).zip(Some(3u32));
    let (x, y) = r.unzip();
    let z = Some(Some(4u32)).flatten().map_or(0, |z| z + 1);
    (*x.unwrap(), y.copied_or(0), z)
}

trait CopiedOr { fn copied_or(self, other: u32) -> u32; }
impl CopiedOr for Option<u32> { fn copied_or(self, other: u32) -> u32 { self.as_ref().copied().or(Some(other)).unwrap_or_default() } }

pub fn case_transpose() -> (bool, u32) {
    let x: Option<Result<u32, Box<u32>>> = Some(Err(Box::new(7)));
    let y: Option<Result<u32, Box<u32>>> = Some(Ok(1));
    (y.transpose().unwrap_or_else(|_| None).is_some(), *x.transpose().err().unwrap())
}
