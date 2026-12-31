// V. Unions: the fields share their memory, so all are borrowed, moved and
// initialised together

use std::mem::ManuallyDrop;

#[derive(Clone, Copy)]
struct Pair {
    x: i32,
    y: i32,
}

#[derive(Clone, Copy)]
union Word {
    n: u32,
    m: i32,
    pair: Pair,
}

union Owner {
    a: ManuallyDrop<Box<i32>>,
    b: ManuallyDrop<Box<i32>>,
    two: (ManuallyDrop<Box<i32>>, ManuallyDrop<Box<i32>>),
    n: usize,
}

struct Outer {
    word: Word,
    owner: Owner,
}

fn new_box(n: i32) -> ManuallyDrop<Box<i32>> {
    ManuallyDrop::new(Box::new(n))
}

fn take(b: ManuallyDrop<Box<i32>>) -> i32 {
    *ManuallyDrop::into_inner(b)
}

// expect: rejected E0499
pub fn case_two_mutable_borrows() -> i32 {
    let mut w = Word { n: 1 };
    unsafe {
        let a = &mut w.n;
        let b = &mut w.m;
        *a = 2;
        *b
    }
}

// expect: rejected E0502
pub fn case_shared_and_mutable() -> i32 {
    let mut w = Word { n: 1 };
    unsafe {
        let a = &w.m;
        let b = &mut w.n;
        *b = 2;
        *a
    }
}

// expect: rejected E0502
pub fn case_part_of_other_field() -> i32 {
    let mut w = Word { pair: Pair { x: 1, y: 2 } };
    unsafe {
        let a = &mut w.pair.y;
        let b = &w.n;
        *a = 2;
        *b as i32
    }
}

// expect: rejected E0506
pub fn case_assign_other_field() -> i32 {
    let mut w = Word { n: 1 };
    let a = unsafe { &w.m };
    w.n = 2;
    *a
}

// expect: rejected E0503
pub fn case_read_other_field() -> i32 {
    let mut w = Word { n: 1 };
    unsafe {
        let a = &mut w.n;
        let b = w.m;
        *a = 2;
        b
    }
}

// expect: rejected E0499
pub fn case_through_reference() -> i32 {
    let mut w = Word { n: 1 };
    let r = &mut w;
    unsafe {
        let a = &mut r.n;
        let b = &mut r.m;
        *a = 2;
        *b
    }
}

// expect: rejected E0499
pub fn case_raw_while_borrowed() -> u32 {
    let mut w = Word { n: 1 };
    let a = unsafe { &mut w.n };
    let p = &raw mut w.m;
    *a = 2;
    unsafe { *p as u32 }
}

// expect: rejected E0502
pub fn case_closure_has_all_fields() -> i32 {
    let mut o = Outer { word: Word { pair: Pair { x: 1, y: 2 } }, owner: Owner { n: 0 } };
    unsafe {
        let mut f = || o.word.pair.x = 3;
        let y = &o.word.pair.y;
        f();
        *y
    }
}

// expect: rejected E0381
pub fn case_never_initialised() -> u32 {
    let mut w: Word;
    w.n = 1;
    unsafe { w.n }
}

// expect: rejected E0381
pub fn case_never_initialised_part() -> i32 {
    let mut w: Word;
    w.pair.x = 1;
    0
}

// expect: rejected E0594
pub fn case_not_mutable() -> u32 {
    let w = Word { n: 1 };
    w.n = 2;
    unsafe { w.n }
}

// expect: rejected E0382
pub fn case_moved_other_field() -> i32 {
    let o = Owner { a: new_box(1) };
    unsafe { take(o.a) + take(o.b) }
}

// expect: rejected E0382
pub fn case_moved_copy_field() -> usize {
    let o = Owner { a: new_box(1) };
    unsafe {
        take(o.a);
        o.n
    }
}

// expect: rejected E0382
pub fn case_moved_part() -> i32 {
    let o = Owner { two: (new_box(1), new_box(2)) };
    unsafe { take(o.two.0) + take(o.two.1) }
}

// expect: rejected E0382
pub fn case_moved_then_part_assigned() -> i32 {
    let mut o = Owner { two: (new_box(1), new_box(2)) };
    unsafe {
        take(o.two.0);
        o.two.1 = new_box(3);
        take(o.two.1)
    }
}

// expect: rejected E0382
pub fn case_moved_by_pattern() -> i32 {
    let o = Owner { a: new_box(1) };
    unsafe {
        let Owner { a } = o;
        take(a) + take(o.b)
    }
}

// expect: rejected E0382
pub fn case_outer_moved() -> i32 {
    let mut o = Outer { word: Word { n: 1 }, owner: Owner { n: 0 } };
    let p = o;
    o.word.n = 2;
    unsafe { p.word.m }
}

// expect: rejected E0507
pub fn case_move_out_of_reference() -> i32 {
    let mut o = Owner { a: new_box(1) };
    let r = &mut o;
    unsafe { take(r.a) }
}

union WithDrop {
    a: ManuallyDrop<Box<i32>>,
    n: usize,
}

impl Drop for WithDrop {
    fn drop(&mut self) {}
}

// expect: rejected E0509
pub fn case_move_out_of_drop() -> i32 {
    let u = WithDrop { a: new_box(1) };
    unsafe { take(u.a) }
}

// expect: rejected E0382
pub fn case_assign_after_move_with_drop() -> usize {
    let mut u = WithDrop { n: 1 };
    let v = u;
    u.n = 2;
    unsafe { v.n }
}
