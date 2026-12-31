// L. `Discriminant`, `OnceCell`, `char::from_u32`, owners of `MaybeUninit`, arrays of cells

use std::cell::{Cell, OnceCell};
use std::mem::{self, discriminant, MaybeUninit};
use std::num::NonZeroUsize;
use std::rc::Rc;

enum Shape {
    Circle(i32),
    Square { side: u8 },
    Nothing,
}

pub fn case_discriminant() -> i32 {
    let a = discriminant(&Shape::Circle(1));
    let b = mem::discriminant(&Shape::Circle(2));
    let c = discriminant(&Shape::Square { side: 1 });
    let d = discriminant(&Shape::Nothing);
    (a == b) as i32 + (a != c) as i32 * 10 + (d == c) as i32 * 100
}

pub fn case_discriminant_in_a_niche() -> bool {
    let x = 3;
    let a = Some(&x);
    let b: Option<&i32> = None;
    discriminant(&a) == discriminant(&b) || discriminant(&a) != discriminant(&Some(&x))
}

pub fn case_discriminant_is_copy() -> bool {
    let a = discriminant(&Shape::Nothing);
    let b = a;
    let r = &a;
    *r == b && a.clone() == b
}

pub fn case_non_zero_numbers() -> i32 {
    let a = NonZeroUsize::new(5).unwrap();
    let b = NonZeroUsize::new(7).unwrap();
    (a == b) as i32 + (a < b) as i32 * 10 + (a.get() == 5) as i32 * 100
}

pub fn case_once_cell() -> i32 {
    let o: OnceCell<i32> = OnceCell::new();
    let empty = o.get().is_none();
    let r = o.get_or_init(|| 5);
    let s = o.get_or_init(|| 6);
    let refused = o.set(3).unwrap_err();
    let t = o.get().unwrap();
    *r + *s * 10 + refused * 100 + *t * 1000 + empty as i32 * 10000 + o.into_inner().unwrap()
}

pub fn case_once_cell_of_a_string() -> usize {
    let mut o = OnceCell::new();
    o.set(String::from("ab")).unwrap();
    o.get_mut().unwrap().push('c');
    let s = o.take();
    s.unwrap().len() * 10 + o.get().is_none() as usize
}

struct Lazy {
    n: i32,
    values: OnceCell<Vec<i32>>,
}

impl Lazy {
    fn values(&self) -> &Vec<i32> {
        self.values.get_or_init(|| vec![self.n; 3])
    }
}

pub fn case_once_cell_in_a_struct() -> i32 {
    let l = Lazy { n: 2, values: OnceCell::new() };
    let v = l.values();
    let w = l.values();
    v[0] * 100 + w[2] * 10 + v.len() as i32
}

pub fn case_once_cell_in_its_own_function() -> bool {
    let o: OnceCell<i32> = OnceCell::new();
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        *o.get_or_init(|| {
            o.set(1).ok();
            2
        })
    }))
    .is_err()
}

pub fn case_characters() -> u32 {
    let a = char::from_u32(0x41).unwrap();
    let b = char::from_u32(0xd800);
    let c = std::char::from_u32(0x110000);
    let d = unsafe { char::from_u32_unchecked(0x42) };
    a as u32 * 1000 + d as u32 * 10 + b.is_none() as u32 + c.is_none() as u32
}

pub fn case_rc_without_a_value() -> i32 {
    let mut r = Rc::<i32>::new_uninit();
    Rc::get_mut(&mut r).unwrap().write(5);
    let r: Rc<i32> = unsafe { r.assume_init() };
    let s = r.clone();
    *r * 10 + Rc::strong_count(&s) as i32
}

pub fn case_rc_slice_without_values() -> i32 {
    let mut r = Rc::<[i32]>::new_uninit_slice(3);
    let elements = Rc::get_mut(&mut r).unwrap();
    elements[0].write(1);
    elements[1].write(2);
    elements[2].write(3);
    let r = unsafe { r.assume_init() };
    r[0] + r[1] * 10 + r[2] * 100
}

pub fn case_box_slice_without_values() -> usize {
    let mut b = Box::<[String]>::new_uninit_slice(3);
    for i in 0..3 {
        b[i].write(String::from("ab"));
    }
    let mut b: Box<[String]> = unsafe { b.assume_init() };
    b[1].push('c');
    b[0].len() * 100 + b[1].len() * 10 + b[2].len()
}

pub fn case_box_without_a_value() -> i32 {
    let mut b = Box::<i32>::new_uninit();
    b.write(3);
    let b = unsafe { b.assume_init() };
    let c = Box::write(Box::new_uninit(), 4);
    let d: Box<MaybeUninit<i32>> = Box::new(MaybeUninit::new(5));
    *b + *c * 10 + *unsafe { d.assume_init() } * 100
}

pub fn case_array_of_cells() -> i32 {
    let a = Cell::new([1, 2, 3]);
    let t: &[Cell<i32>; 3] = a.as_array_of_cells();
    t[0].set(5);
    t[1].set(t[0].get());
    let b = a.get();
    b[0] * 100 + b[1] * 10 + b[2]
}

pub fn case_array_of_cells_from_mut() -> i32 {
    let mut a = [1, 2, 3];
    let cells = Cell::from_mut(&mut a).as_array_of_cells();
    cells[2].set(8);
    for x in cells {
        x.set(x.get() + 1);
    }
    a[0] * 100 + a[1] * 10 + a[2]
}
