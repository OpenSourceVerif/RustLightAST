// What a raw pointer writes where a value was moved out is not the variable's: it is not dropped.
use std::cell::Cell;

use std::ptr;

struct D<'a> { c: &'a Cell<u32>, n: u32, m: [u32; 2] }

impl<'a> Drop for D<'a> { fn drop(&mut self) { self.c.set(self.c.get() * 10 + self.n); } }

fn d(c: &Cell<u32>, n: u32) -> D<'_> { D { c, n, m: [n, n + 1] } }

pub fn case_part_of_a_variable() -> u32 {
    let c = Cell::new(0);
    {
        let mut x = d(&c, 1);
        let p = &raw mut x;
        let y = x;
        unsafe { (*p).n = 5; (*p).m[1] = 7; c.set((*p).n + (*p).m[1]); }
        drop(y);
    }
    c.get()
}

pub fn case_part_and_again() -> u32 {
    let c = Cell::new(0);
    {
        let mut x = d(&c, 1);
        let p = &raw mut x;
        let q = &raw mut x.m;
        drop(x);
        unsafe { (*q)[0] = 7; q.cast::<u32>().add(1).write(3); c.set(c.get() * 100 + (*p).m[0] * 10 + (*q)[1]); }
        x = d(&c, 2);
        c.set(c.get() + x.m[0]);
    }
    c.get()
}

pub fn case_whole_box() -> u32 {
    let c = Cell::new(0);
    {
        let mut b = Box::new(d(&c, 1));
        let p = &raw mut *b;
        let y = *b;
        unsafe { ptr::write(p, d(&c, 2)); }
        drop(y);
        c.set(c.get() * 10 + 5);
    }
    c.get()
}

pub fn case_part_of_a_box() -> u32 {
    let c = Cell::new(0);
    {
        let mut b = Box::new(d(&c, 1));
        let p = &raw mut *b;
        let y = *b;
        unsafe { (*p).n = 6; c.set((*p).n); }
        drop(y);
        *b = d(&c, 3);
        c.set(c.get() * 10 + 5);
    }
    c.get()
}

pub fn case_part_of_a_tuple() -> u32 {
    let c = Cell::new(0);
    {
        let mut t = (d(&c, 1), d(&c, 2));
        let p = &raw mut t;
        let y = t.0;
        unsafe { (*p).0.n = 8; c.set((*p).0.n); }
        drop(y);
    }
    c.get()
}

pub fn case_reference_to_all() -> u32 {
    let mut x = (1u32, [2u32, 3]);
    let p = &raw mut x;
    let y = Some(x);
    let r = unsafe { &mut *p };
    r.1[1] = 9;
    r.1[1] + y.unwrap().0
}

pub fn case_box_in_a_box() -> u32 {
    let c = Cell::new(0);
    {
        let mut b = Box::new((Box::new(d(&c, 1)), 4u32));
        let p = &raw mut b.1;
        let y = b.0;
        unsafe { *p += 1; }
        c.set(b.1);
        drop(y);
    }
    c.get()
}

pub fn case_reference_to_the_part() -> u32 {
    let c = Cell::new(0);
    {
        let mut t = (d(&c, 1), 5u32);
        let p = &raw mut t;
        let y = t.0;
        let r = unsafe { &mut (*p).0 };
        r.n = 8;
        c.set(r.n + t.1);
        drop(y);
    }
    c.get()
}

pub fn case_scalar() -> u32 {
    let b = Box::new((1u32, String::from("a")));
    let p = &raw const b.1;
    let s = b.1;
    unsafe { ptr::write(p as *mut String, String::from("bcd")); }
    let n = unsafe { (&*p).len() as u32 };
    unsafe { ptr::drop_in_place(p as *mut String); }
    n * 10 + s.len() as u32 + b.0
}
