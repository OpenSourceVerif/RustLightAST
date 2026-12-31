// T. Tree Borrows: what the rules allow

use std::cell::{Cell, UnsafeCell};

struct Holder<'a> {
    r: &'a mut i32,
    n: i32,
}

#[repr(C)]
struct Pair {
    a: i32,
    b: i32,
}

struct WithCell {
    c: UnsafeCell<i32>,
    n: i32,
}

fn use_and_return(r: &mut i32, p: *mut i32) -> *mut i32 {
    *r += 1;
    p
}

// Nothing was written through r, so the read of others does not matter.
fn only_read_beside(_r: &mut i32, p: *const i32) -> i32 {
    unsafe { *p }
}

fn take_holder(h: Holder<'_>) -> i32 {
    *h.r += h.n;
    *h.r
}

fn take_box(mut b: Box<i32>) -> Box<i32> {
    *b += 1;
    b
}

fn increment(c: &WithCell) -> i32 {
    unsafe {
        *c.c.get() += 1;
    }
    c.n
}

fn first(p: *mut Pair) -> &'static mut i32 {
    unsafe { &mut *(p as *mut i32) }
}

pub fn case_pointer_returned_from_a_call() -> i32 {
    let mut x: i32 = 1;
    let p: *mut i32 = &raw mut x;
    let q: *mut i32 = use_and_return(unsafe { &mut *p }, p);
    unsafe {
        *q += 1;
    }
    x
}

pub fn case_argument_never_used() -> i32 {
    let mut x: i32 = 5;
    let p: *mut i32 = &raw mut x;
    let n: i32 = only_read_beside(unsafe { &mut *p }, p);
    x += 1;
    n * 10 + x
}

// The pointer comes from the argument itself.
pub fn case_pointer_made_inside_the_call() -> i32 {
    fn write(r: &mut i32) -> i32 {
        let p: *mut i32 = &raw mut *r;
        unsafe {
            *p = 5;
        }
        *r += 1;
        unsafe { *p }
    }
    let mut x: i32 = 1;
    write(&mut x)
}

pub fn case_reference_in_a_struct_as_argument() -> i32 {
    let mut x: i32 = 1;
    let n: i32 = take_holder(Holder { r: &mut x, n: 4 });
    x += 1;
    n * 10 + x
}

pub fn case_box_as_argument_and_back() -> i32 {
    let mut b: Box<i32> = take_box(Box::new(1));
    let p: *mut i32 = &raw mut *b;
    unsafe {
        *p += 1;
    }
    b = take_box(b);
    *b
}

// Every byte has a state of its own.
pub fn case_bytes_beside_each_other() -> [u8; 4] {
    let mut a: [u8; 4] = [1, 2, 3, 4];
    let p: *mut u8 = &raw mut a as *mut u8;
    unsafe {
        let r: &mut u8 = &mut *p.add(1);
        *r = 7;
        *p.add(2) = 8;
        *p = 6;
        *r += 1;
    }
    a
}

pub fn case_halves_of_an_integer() -> u32 {
    let mut x: u32 = 0;
    let p: *mut u16 = &raw mut x as *mut u16;
    unsafe {
        let low: &mut u16 = &mut *p;
        let high: &mut u16 = &mut *p.add(1);
        *low = 1;
        *high = 2;
        *low += 1;
        *high += 1;
    }
    x
}

pub fn case_fields_by_casts() -> i32 {
    let mut s: Pair = Pair { a: 1, b: 2 };
    let p: *mut Pair = &raw mut s;
    unsafe {
        let a: &mut i32 = &mut *(p as *mut i32);
        let b: &mut i32 = &mut *(p as *mut i32).add(1);
        *a += 5;
        *b += 5;
        *a += *b;
    }
    s.a * 10 + s.b
}

pub fn case_field_written_beside_a_reference() -> i32 {
    let mut s: Pair = Pair { a: 1, b: 2 };
    let p: *mut Pair = &raw mut s;
    let a: &mut i32 = first(p);
    *a = 5;
    unsafe {
        (*p).b = 6;
    }
    *a += 1;
    s.a * 10 + s.b
}

// The reference is to the first field; a pointer made from it may go to the second.
pub fn case_pointer_beyond_its_reference() -> i32 {
    let mut s: Pair = Pair { a: 1, b: 2 };
    let r: &mut Pair = &mut s;
    let p: *mut i32 = &raw mut r.a;
    unsafe {
        *p.add(1) = 5;
    }
    r.a * 10 + r.b
}

pub fn case_cell_in_a_struct() -> i32 {
    let s: WithCell = WithCell {
        c: UnsafeCell::new(1),
        n: 5,
    };
    let r: &WithCell = &s;
    let n: i32 = increment(r) + increment(&s);
    unsafe { *r.c.get() * 10 + n }
}

pub fn case_pointer_to_the_cell_kept() -> i32 {
    let s: WithCell = WithCell {
        c: UnsafeCell::new(1),
        n: 5,
    };
    let p: *mut i32 = s.c.get();
    increment(&s);
    unsafe {
        *p += 1;
        *s.c.get() * 10 + s.n
    }
}

pub fn case_cells_in_an_array() -> i32 {
    let a: [Cell<i32>; 3] = [Cell::new(1), Cell::new(2), Cell::new(3)];
    let r: &[Cell<i32>] = &a;
    let p: *mut i32 = a[1].as_ptr();
    r[1].set(5);
    unsafe {
        *p += 1;
    }
    r[0].set(r[1].get());
    a[0].get() * 10 + a[1].get()
}

// A &mut may be used as a cell, and as a &mut again afterwards.
pub fn case_cell_from_mut() -> i32 {
    let mut x: i32 = 1;
    let r: &mut i32 = &mut x;
    {
        let c: &Cell<i32> = unsafe { &*(&raw mut *r as *const Cell<i32>) };
        let d: &Cell<i32> = c;
        c.set(2);
        d.set(c.get() + 1);
    }
    *r += 1;
    x
}

pub fn case_pointer_kept_over_a_reborrow() -> i32 {
    let mut x: i32 = 1;
    let r: &mut i32 = &mut x;
    let p: *mut i32 = &raw mut *r;
    {
        let s: &mut i32 = unsafe { &mut *p };
        *s += 1;
    }
    unsafe {
        *p += 1;
    }
    *r += 1;
    x
}

pub fn case_pointer_kept_over_a_shared_reborrow() -> i32 {
    let mut x: i32 = 1;
    let r: &mut i32 = &mut x;
    let p: *mut i32 = &raw mut *r;
    let s: i32 = {
        let t: &i32 = &*r;
        *t + unsafe { *p }
    };
    unsafe {
        *p += s;
    }
    x
}

// From a &, only to read
pub fn case_mut_pointer_from_shared_reference() -> i32 {
    let x: i32 = 5;
    let p: *mut i32 = &x as *const i32 as *mut i32;
    unsafe { *p }
}

// `&raw const` of a variable is as good as `&raw mut`.
pub fn case_const_pointer_made_mutable() -> i32 {
    let mut x: i32 = 5;
    let p: *mut i32 = &raw const x as *mut i32;
    unsafe {
        *p += 1;
    }
    x += 1;
    x
}

pub fn case_pointer_through_a_number_beside_a_reference() -> i32 {
    let mut x: i32 = 1;
    let n: usize = &raw mut x as usize;
    unsafe {
        let r: &mut i32 = &mut *(n as *mut i32);
        *r += 1;
        *(n as *mut i32) += 1;
    }
    x
}

// The closure is moved, and the reference in it is used only by the closure.
pub fn case_closure_moved() -> i32 {
    let mut x: i32 = 1;
    let r: &mut i32 = &mut x;
    let mut f = move || {
        *r += 1;
        *r
    };
    f();
    let mut g = f;
    g() * 10 + g()
}

pub fn case_pointer_made_in_a_closure() -> i32 {
    let mut x: i32 = 1;
    let p: *mut i32 = &raw mut x;
    let f = move || unsafe {
        *p += 1;
        *p
    };
    let n: i32 = f();
    unsafe {
        *p += 1;
    }
    n * 10 + f()
}

pub fn case_two_shared_references_to_parts() -> u8 {
    let x: u32 = 0x04030201;
    let r: &u32 = &x;
    let b: &[u8; 4] = unsafe { &*(r as *const u32 as *const [u8; 4]) };
    b[0] + b[3] + *r as u8
}

// Moving a closure does not make the references in it new, as it would with a struct.
pub fn case_reference_in_a_moved_closure() -> i32 {
    let mut x: i32 = 0;
    let r: &mut i32 = &mut x;
    let p: *mut i32 = &raw mut *r;
    let f = move || {
        *r += 1;
        *r
    };
    let mut g = f;
    unsafe {
        *p = 5;
    }
    g()
}

pub fn case_box_in_a_moved_closure() -> i32 {
    let mut b: Box<i32> = Box::new(0);
    let p: *mut i32 = &raw mut *b;
    let f = move || *b;
    let g = f;
    unsafe {
        *p = 5;
    }
    g()
}

fn call_beside<F: FnMut() -> i32>(mut f: F, p: *mut i32) -> i32 {
    let n: i32 = f();
    unsafe {
        *p = 5;
    }
    n
}

// And they are not protected when the closure is an argument.
pub fn case_reference_in_a_closure_as_argument() -> i32 {
    let mut x: i32 = 0;
    let r: &mut i32 = &mut x;
    let p: *mut i32 = &raw mut *r;
    let n: i32 = call_beside(
        move || {
            *r += 1;
            *r
        },
        p,
    );
    n * 10 + x
}

fn box_beside(_b: Box<&mut i32>, p: *mut i32) {
    unsafe {
        *p = 3;
    }
}

fn reference_beside(r: &mut &mut i32, p: *mut i32) {
    **r = 1;
    unsafe {
        *p = 3;
    }
}

// Only the outer reference is an argument.
pub fn case_reference_behind_an_argument() -> [i32; 2] {
    let mut x: i32 = 1;
    let mut y: i32 = 1;
    let p: *mut i32 = &raw mut x;
    let q: *mut i32 = &raw mut y;
    box_beside(Box::new(unsafe { &mut *p }), p);
    reference_beside(&mut unsafe { &mut *q }, q);
    [x, y]
}

fn pointer_beside(_r: &mut i32, p: *mut i32) -> *mut i32 {
    let second: &mut i32 = unsafe { &mut *p.add(1) };
    (&raw mut *second).wrapping_sub(1)
}

// The argument was not written, so its end counts as a read only.
pub fn case_end_of_a_function_is_a_read() -> i32 {
    let mut a: [i32; 2] = [1, 2];
    let p: *mut i32 = &raw mut a as *mut i32;
    unsafe {
        let q: *mut i32 = pointer_beside(&mut *p, p);
        *q += 5;
    }
    a[0]
}

// The same as in a function, but without its end
pub fn case_no_function_ends() -> i32 {
    let mut a: [i32; 2] = [1, 2];
    let p: *mut i32 = &raw mut a as *mut i32;
    unsafe {
        let r: &mut i32 = &mut *p;
        *r = 5;
        let second: &mut i32 = &mut *p.add(1);
        *(&raw mut *second).wrapping_sub(1)
    }
}

fn beyond(r: &mut u8, p: *mut u8) -> u8 {
    unsafe {
        *p.add(1) = 1;
    }
    *r
}

pub fn case_byte_beside_the_argument() -> u8 {
    let mut a: [u8; 2] = [7; 2];
    let p: *mut u8 = &raw mut a as *mut u8;
    beyond(unsafe { &mut *p }, p) + a[1]
}
