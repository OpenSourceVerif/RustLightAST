// T. Tree Borrows: what the rules forbid

use std::cell::{Cell, UnsafeCell};

struct Holder<'a> {
    r: &'a mut i32,
}

struct Shared<'a> {
    r: &'a i32,
}

#[repr(C)]
struct Pair {
    a: i32,
    b: i32,
}

struct WithCell {
    c: Cell<i32>,
    n: i32,
}

fn set(p: *mut i32) {
    unsafe {
        *p = 6;
    }
}

fn write_then_pointer(r: &mut i32, p: *mut i32) {
    *r = 1;
    unsafe {
        *p = 2;
    }
}

fn holder_then_pointer(h: Holder<'_>, p: *const i32) -> i32 {
    *h.r = 1;
    unsafe { *p }
}

fn shared_then_pointer(_h: Shared<'_>, p: *mut i32) {
    unsafe {
        *p = 1;
    }
}

fn option_then_pointer(_r: Option<&mut i32>, p: *mut i32) {
    unsafe {
        *p = 1;
    }
}

fn read_box_beside(mut b: Box<i32>, p: *const i32) -> i32 {
    *b = 1;
    unsafe { *p }
}

fn free_during_the_call(_r: &i32, p: *mut i32) {
    unsafe {
        drop(Box::from_raw(p));
    }
}

fn inner_call(r: &mut i32, p: *mut i32) {
    fn write(p: *mut i32) {
        unsafe {
            *p = 1;
        }
    }
    write(p);
    *r = 2;
}

fn write_field(n: &i32, s: *mut Pair) -> i32 {
    unsafe {
        *s = Pair { a: 1, b: 2 };
    }
    *n
}

// expect: ub alias
pub fn case_argument_written_by_a_pointer_after_its_write() -> i32 {
    let mut x: i32 = 0;
    let p: *mut i32 = &raw mut x;
    write_then_pointer(unsafe { &mut *p }, p);
    x
}

// expect: ub alias
pub fn case_argument_in_a_struct_and_a_read() -> i32 {
    let mut x: i32 = 0;
    let p: *mut i32 = &raw mut x;
    holder_then_pointer(
        Holder {
            r: unsafe { &mut *p },
        },
        p,
    )
}

// expect: ub alias
pub fn case_shared_reference_in_a_struct_as_argument() -> i32 {
    let mut x: i32 = 0;
    let p: *mut i32 = &raw mut x;
    shared_then_pointer(Shared { r: unsafe { &*p } }, p);
    x
}

// expect: ub alias
pub fn case_reference_in_an_option_as_argument() -> i32 {
    let mut x: i32 = 0;
    let p: *mut i32 = &raw mut x;
    option_then_pointer(Some(unsafe { &mut *p }), p);
    x
}

// expect: ub alias
pub fn case_box_argument_and_a_read() -> i32 {
    let mut b: Box<i32> = Box::new(0);
    let p: *const i32 = &raw mut *b;
    read_box_beside(b, p)
}

// expect: ub alias
pub fn case_shared_argument_freed() {
    let p: *mut i32 = Box::into_raw(Box::new(0));
    free_during_the_call(unsafe { &*p }, p);
}

// The argument of the outer function is still protected in the inner one.
// expect: ub alias
pub fn case_argument_of_the_caller() -> i32 {
    let mut x: i32 = 0;
    let p: *mut i32 = &raw mut x;
    inner_call(unsafe { &mut *p }, p);
    x
}

// expect: ub alias
pub fn case_whole_struct_written_beside_a_field() -> i32 {
    let mut s: Pair = Pair { a: 5, b: 6 };
    let p: *mut Pair = &raw mut s;
    write_field(unsafe { &(*p).b }, p)
}

// expect: ub alias
pub fn case_closure_argument() -> i32 {
    let mut x: i32 = 0;
    let p: *mut i32 = &raw mut x;
    let f = move |r: &mut i32| {
        *r = 1;
        unsafe {
            *p = 2;
        }
    };
    f(unsafe { &mut *p });
    x
}

// The closure has a &mut to x from the time when it is made.
// expect: ub alias
pub fn case_variable_of_a_closure() -> i32 {
    let mut x: i32 = 0;
    let p: *mut i32 = &raw mut x;
    let mut f = || {
        x += 1;
        x
    };
    f();
    unsafe {
        *p = 5;
    }
    f()
}

// expect: ub alias
pub fn case_shared_reference_in_a_closure() -> i32 {
    let mut x: i32 = 0;
    let p: *mut i32 = &raw mut x;
    let r: &i32 = unsafe { &*p };
    let f = move || *r;
    unsafe {
        *p = 5;
    }
    f()
}

// expect: ub alias
pub fn case_byte_of_an_integer() -> u32 {
    let mut x: u32 = 0;
    let p: *mut u32 = &raw mut x;
    unsafe {
        let r: &mut u32 = &mut *p;
        *r = 1;
        *(p as *mut u8).add(3) = 1;
        *r
    }
}

// expect: ub alias
pub fn case_integer_around_a_byte() -> u8 {
    let mut x: u32 = 0;
    let p: *mut u32 = &raw mut x;
    unsafe {
        let r: &u8 = &*(p as *const u8).add(2);
        *p = 5;
        *r
    }
}

// The two arrays share the byte in the middle.
// expect: ub alias
pub fn case_overlapping_arrays() -> u8 {
    let mut a: [u8; 3] = [0; 3];
    let p: *mut u8 = &raw mut a as *mut u8;
    unsafe {
        let r: &mut [u8; 2] = &mut *(p as *mut [u8; 2]);
        let s: &mut [u8; 2] = &mut *(p.add(1) as *mut [u8; 2]);
        r[1] = 1;
        s[0] = 2;
        r[1]
    }
}

// expect: ub alias
pub fn case_struct_reference_after_a_field_by_cast() -> i32 {
    let mut s: Pair = Pair { a: 1, b: 2 };
    let p: *mut Pair = &raw mut s;
    unsafe {
        let r: &mut Pair = &mut *p;
        r.b = 5;
        *(p as *mut i32).add(1) = 6;
        r.b
    }
}

// Only the cell in the struct may change behind the reference.
// expect: ub alias
pub fn case_field_beside_a_cell() -> i32 {
    let mut s: WithCell = WithCell {
        c: Cell::new(1),
        n: 5,
    };
    let p: *mut WithCell = &raw mut s;
    let r: &WithCell = unsafe { &*p };
    r.c.set(2);
    unsafe {
        (*p).n = 6;
    }
    r.n
}

// expect: ub alias
pub fn case_cell_with_a_mutable_reference_inside() -> i32 {
    let c: UnsafeCell<[i32; 2]> = UnsafeCell::new([1, 2]);
    unsafe {
        let r: &mut i32 = &mut (*c.get())[0];
        *r = 3;
        *c.get() = [4, 5];
        *r
    }
}

// expect: ub alias
pub fn case_element_of_a_shared_slice() -> i32 {
    let mut a: [i32; 2] = [1, 2];
    let s: &[i32] = &a;
    set(s.as_ptr() as *mut i32);
    a[0] += 1;
    a[0]
}

// expect: ub alias
pub fn case_cast_const_of_a_shared_reborrow() -> i32 {
    let mut x: i32 = 5;
    let r: &mut i32 = &mut x;
    set(std::ptr::from_ref(&*r).cast_mut());
    *r
}

// The write through the old reference ends the pointer made from the new one.
// expect: ub alias
pub fn case_pointer_from_a_reborrow() -> i32 {
    let mut x: i32 = 1;
    let r: &mut i32 = &mut x;
    let p: *mut i32 = {
        let s: &mut i32 = &mut *r;
        &raw mut *s
    };
    *r = 2;
    unsafe { *p }
}

// expect: ub alias
pub fn case_pointer_used_during_a_reborrow() -> i32 {
    let mut x: i32 = 1;
    let r: &mut i32 = &mut x;
    let p: *mut i32 = &raw mut *r;
    let s: &mut i32 = unsafe { &mut *p };
    *s = 2;
    unsafe {
        *p = 3;
    }
    *s
}

// expect: ub alias
pub fn case_slice_while_an_element_is_written() -> i32 {
    let mut v: Vec<i32> = vec![1, 2, 3];
    let p: *mut i32 = v.as_mut_ptr();
    let s: &[i32] = unsafe { std::slice::from_raw_parts(p, 3) };
    unsafe {
        *p.add(2) = 5;
    }
    s[2]
}

// expect: ub alias
pub fn case_reference_from_a_transmute() -> i32 {
    let mut x: i32 = 1;
    let r: &i32 = &x;
    let s: &mut i32 = unsafe { std::mem::transmute::<*const i32, &mut i32>(r) };
    *s = 2;
    x += 1;
    x
}

fn pointer_beside(r: &mut i32, p: *mut i32) -> *mut i32 {
    *r = 5;
    let second: &mut i32 = unsafe { &mut *p.add(1) };
    (&raw mut *second).wrapping_sub(1)
}

// When the function returns, its argument counts as written once more. That ends
// the pointer, which was made from another reference after the write to r.
// expect: ub alias
pub fn case_end_of_a_function_is_a_write() -> i32 {
    let mut a: [i32; 2] = [1, 2];
    let p: *mut i32 = &raw mut a as *mut i32;
    unsafe {
        let q: *mut i32 = pointer_beside(&mut *p, p);
        *q
    }
}

fn dead_reference(r: &mut i32) -> &mut i32 {
    let p: *mut i32 = &raw mut *r;
    unsafe {
        let s: &mut i32 = &mut *p;
        *s = 1;
        *p = 2;
        s
    }
}

// The result is not used, but returning it is a use.
// expect: ub alias
pub fn case_dead_reference_returned() {
    dead_reference(&mut 0);
}

fn beyond(r: &mut u8, p: *mut u8) -> u8 {
    let q: *mut u8 = &raw mut *r;
    unsafe {
        let x: u8 = *q.add(1);
        *p.add(1) = 1;
        x
    }
}

// What was read through a pointer made from the argument is protected too.
// expect: ub alias
pub fn case_byte_beyond_the_argument() -> u8 {
    let mut a: [u8; 2] = [0; 2];
    let p: *mut u8 = &raw mut a as *mut u8;
    beyond(unsafe { &mut *p }, p)
}

fn element_beside(_s: &mut [i32], p: *mut i32) {
    unsafe {
        *p.add(1) = 3;
    }
}

// expect: ub alias
pub fn case_element_of_a_slice_argument() -> i32 {
    let mut a: [i32; 2] = [1, 2];
    let p: *mut i32 = &raw mut a as *mut i32;
    element_beside(unsafe { std::slice::from_raw_parts_mut(p, 2) }, p);
    a[1]
}

fn cell_then_pointer(_c: Cell<&mut i32>, p: *mut i32) {
    unsafe {
        *p = 3;
    }
}

// expect: ub alias
pub fn case_reference_in_a_cell_as_argument() -> i32 {
    let mut x: i32 = 1;
    let p: *mut i32 = &raw mut x;
    cell_then_pointer(Cell::new(unsafe { &mut *p }), p);
    x
}
