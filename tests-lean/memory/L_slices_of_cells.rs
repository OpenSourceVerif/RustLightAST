// L. `Cell<[T]>` and `UnsafeCell<[T]>`, and slices of cells

use std::cell::{Cell, UnsafeCell};
use std::rc::Rc;

pub fn case_as_slice_of_cells() -> i32 {
    let mut a = [1, 2, 3];
    let s: &Cell<[i32]> = Cell::from_mut(&mut a[..]);
    let t: &[Cell<i32>] = s.as_slice_of_cells();
    t[0].set(5);
    t[1].set(t[0].get());
    a[0] + a[1] * 10 + a[2] * 100
}

pub fn case_neighbours() -> i32 {
    let mut v = vec![1, 2, 3, 4];
    let s = Cell::from_mut(v.as_mut_slice()).as_slice_of_cells();
    for i in 0..3 {
        s[i].set(s[i].get() + s[i + 1].get());
    }
    s[0].swap(&s[3]);
    v[0] * 1000 + v[1] * 100 + v[2] * 10 + v[3]
}

pub fn case_part() -> i32 {
    let mut a = [1, 2, 3, 4];
    let s = Cell::from_mut(&mut a[1..]).as_slice_of_cells();
    let (x, y) = s.split_at(1);
    x[0].set(9);
    y[1].set(7);
    a[1] * 10 + a[3]
}

pub fn case_array_becomes_a_slice() -> i32 {
    let a = Cell::new([1, 2]);
    let s: &Cell<[i32]> = &a;
    s.as_slice_of_cells()[1].set(4);
    a.get()[1]
}

fn total(s: &Cell<[i32]>) -> i32 {
    let mut n = 0;
    for x in s.as_slice_of_cells() {
        n += x.get();
    }
    n
}

pub fn case_argument() -> i32 {
    let mut a = [1, 2, 3];
    total(&Cell::new([4, 5])) * 10 + total(Cell::from_mut(&mut a))
}

pub fn case_by_a_raw_pointer() -> i32 {
    let mut a = [1, 2, 3];
    let p = &mut a[..] as *mut [i32];
    let t = unsafe { &*(p as *const Cell<[i32]> as *const [Cell<i32>]) };
    t[1].set(5);
    a[1]
}

pub fn case_as_ptr() -> i32 {
    let mut a = [1, 2, 3];
    let s = Cell::from_mut(&mut a[..]);
    let p: *mut [i32] = s.as_ptr();
    unsafe {
        (*p)[1] = 5;
        let r = &*p;
        r[1] * 10 + r.len() as i32
    }
}

pub fn case_unsafe_cell() -> i32 {
    let mut a = [1, 2, 3];
    let u: &mut UnsafeCell<[i32]> = UnsafeCell::from_mut(&mut a[..]);
    u.get_mut()[2] = 8;
    unsafe { (&mut *u.get())[0] = 4 };
    a[0] + a[2] * 10
}

pub fn case_size() -> usize {
    let mut a = [1, 2, 3];
    let s = Cell::from_mut(&mut a[..]);
    size_of_val(s) * 100 + size_of_val(s.as_slice_of_cells())
}

pub fn case_owners() -> i32 {
    let b: Box<[i32]> = Box::new([1, 2, 3]);
    let b = unsafe { Box::from_raw(Box::into_raw(b) as *mut Cell<[i32]>) };
    b.as_slice_of_cells()[1].set(6);
    let r: Rc<[i32]> = Rc::new([1, 2, 3]);
    let r = unsafe { Rc::from_raw(Rc::into_raw(r) as *const Cell<[i32]>) };
    let s = r.clone();
    r.as_slice_of_cells()[1].set(7);
    b.as_slice_of_cells()[1].get() * 10 + s.as_slice_of_cells()[1].get()
}
