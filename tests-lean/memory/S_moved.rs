// A variable that was moved away and is written again through a raw pointer: the
// variable does not own the new value, so it does not drop it.

use std::cell::Cell;

struct Loud<'a>(&'a Cell<i32>, i32);

impl Drop for Loud<'_> {
    fn drop(&mut self) {
        self.0.set(self.0.get() * 10 + self.1);
    }
}

struct Two<'a> {
    a: Loud<'a>,
    b: Loud<'a>,
}

pub fn case_whole() -> i32 {
    let c: Cell<i32> = Cell::new(0);
    {
        let mut x: Loud = Loud(&c, 1);
        let p: *mut Loud = &raw mut x;
        drop(x);
        unsafe {
            p.write(Loud(&c, 2));
        }
    }
    c.get()
}

pub fn case_field() -> i32 {
    let c: Cell<i32> = Cell::new(0);
    {
        let mut x: Two = Two { a: Loud(&c, 1), b: Loud(&c, 2) };
        let p: *mut Loud = &raw mut x.a;
        drop(x.a);
        unsafe {
            p.write(Loud(&c, 3));
        }
    }
    c.get()
}

pub fn case_struct_with_a_moved_field() -> i32 {
    let c: Cell<i32> = Cell::new(0);
    {
        let mut x: Two = Two { a: Loud(&c, 1), b: Loud(&c, 2) };
        let p: *mut Two = &raw mut x;
        drop(x.a);
        unsafe {
            p.write(Two { a: Loud(&c, 3), b: Loud(&c, 4) });
        }
    }
    c.get()
}

pub fn case_assigned_again() -> i32 {
    let c: Cell<i32> = Cell::new(0);
    {
        let mut x: Loud = Loud(&c, 1);
        let p: *mut Loud = &raw mut x;
        drop(x);
        unsafe {
            p.write(Loud(&c, 2));
        }
        x = Loud(&c, 3);
        let _y: &Loud = &x;
    }
    c.get()
}

pub fn case_read_back() -> i32 {
    let c: Cell<i32> = Cell::new(0);
    {
        let mut x: Loud = Loud(&c, 1);
        let p: *mut Loud = &raw mut x;
        drop(x);
        unsafe {
            p.write(Loud(&c, 2));
            drop(p.read());
        }
    }
    c.get()
}

pub fn case_not_moved() -> i32 {
    let c: Cell<i32> = Cell::new(0);
    {
        let mut x: Loud = Loud(&c, 1);
        let p: *mut Loud = &raw mut x;
        unsafe {
            p.write(Loud(&c, 2));
        }
    }
    c.get()
}
