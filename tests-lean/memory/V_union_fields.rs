// V. Unions: another field gets a value, and the union is initialised by it

use std::mem::ManuallyDrop;

#[derive(Clone, Copy)]
union Word {
    n: u32,
    m: i32,
    half: u16,
}

union Owner {
    a: ManuallyDrop<Box<i32>>,
    b: ManuallyDrop<Box<i32>>,
    n: usize,
}

struct Outer {
    owner: Owner,
}

fn new_box(n: i32) -> ManuallyDrop<Box<i32>> {
    ManuallyDrop::new(Box::new(n))
}

fn take(b: ManuallyDrop<Box<i32>>) -> i32 {
    *ManuallyDrop::into_inner(b)
}

pub fn case_assign_other_field() -> u16 {
    let mut w = Word { n: 1 };
    w.half = 7;
    unsafe { w.half }
}

pub fn case_assign_in_turns() -> i32 {
    let mut w = Word { n: 1 };
    w.m = -3;
    let a = unsafe { w.m };
    w.n = 4;
    a + unsafe { w.n } as i32
}

pub fn case_moved_and_assigned() -> i32 {
    let mut o = Owner { a: new_box(1) };
    unsafe {
        let x = take(o.a);
        o.a = new_box(2);
        x * 10 + take(o.a)
    }
}

pub fn case_moved_and_other_assigned() -> i32 {
    let mut o = Owner { a: new_box(1) };
    unsafe {
        let x = take(o.a);
        o.b = new_box(3);
        x * 10 + take(o.b)
    }
}

pub fn case_moved_whole_and_assigned() -> usize {
    let mut o = Owner { a: new_box(1) };
    let p = o;
    o.n = 5;
    unsafe {
        take(p.a);
        o.n
    }
}

pub fn case_moved_in_one_branch() -> usize {
    let mut o = Owner { a: new_box(1) };
    unsafe {
        if *(*o.a) == 1 {
            take(o.a);
        }
        o.n = 6;
        o.n
    }
}

pub fn case_moved_in_struct() -> i32 {
    let mut o = Outer { owner: Owner { a: new_box(1) } };
    unsafe {
        take(o.owner.a);
        o.owner.b = new_box(4);
        let p = o;
        take(p.owner.b)
    }
}

pub fn case_loop() -> i32 {
    let mut o = Owner { n: 0 };
    let mut sum = 0;
    for i in 0..3 {
        o.a = new_box(i);
        let p = o;
        sum += unsafe { take(p.a) };
        o.n = 0;
    }
    sum
}
