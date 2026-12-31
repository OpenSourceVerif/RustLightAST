// The value is lent to the function that drops it, if an implementation of `Drop` runs for a part.
use std::cell::Cell;

use std::ptr;

struct Poke(*mut u8);

impl Drop for Poke { fn drop(&mut self) { if !self.0.is_null() { unsafe { *self.0 += 1; } } } }

struct Peek(*const u8);

impl Drop for Peek { fn drop(&mut self) { if !self.0.is_null() { unsafe { let _x = *self.0; } } } }

struct Own(u32);

impl Drop for Own { fn drop(&mut self) { self.0 += 1; } }

unsafe fn drop_a(p: *mut Poke) { unsafe { ptr::drop_in_place(p) } }

pub fn case_neighbour_in_a_cell() -> u8 {
    struct S { a: Poke, b: Cell<u8> }
    let mut s = std::mem::ManuallyDrop::new(S { a: Poke(ptr::null_mut()), b: Cell::new(4) });
    let p = &raw mut *s;
    unsafe { (*p).a.0 = (*p).b.as_ptr(); drop_a(&mut (*p).a); (*p).b.get() }
}

pub fn case_only_the_field_is_dropped() -> u8 {
    struct S { a: Poke, b: u8 }
    let mut s = std::mem::ManuallyDrop::new(S { a: Poke(ptr::null_mut()), b: 4 });
    let p = &raw mut *s;
    unsafe { (*p).a.0 = &raw mut (*p).b; ptr::drop_in_place(&raw mut (*p).a); (*p).b }
}

pub fn case_after_a_partial_move() -> u8 {
    struct S { a: Poke, b: u8, c: Box<u8> }
    let out;
    {
        let mut s = S { a: Poke(ptr::null_mut()), b: 4, c: Box::new(1) };
        let p = &raw mut s;
        unsafe { (*p).a.0 = &raw mut (*p).b; }
        out = s.c;
    }
    *out
}

pub fn case_peek_at_a_neighbour() -> u8 {
    struct S { a: Peek, b: u8 }
    let mut s = S { a: Peek(ptr::null()), b: 4 };
    let p = &raw mut s;
    unsafe { (*p).a.0 = &raw const (*p).b; ptr::drop_in_place(p); (*p).b }
}

pub fn case_other_storage() -> u8 {
    let mut n = 3u8;
    let p = &raw mut n;
    { let _s = (Poke(p), Poke(p), [Poke(p)]); }
    unsafe { *p }
}

pub fn case_assignment_drops() -> u32 {
    let mut s = (Own(1), Own(2));
    let p = &raw mut s;
    unsafe { *p = (Own(3), Own(4)); }
    s.0.0 * 10 + s.1.0
}

// expect: panic
pub fn case_panic_in_a_drop() -> u32 {
    struct Bad; impl Drop for Bad { fn drop(&mut self) { panic!("bad") } }
    let s = (Own(1), Bad, Own(2));
    drop(s);
    1
}

pub fn case_enum_with_parts() -> u32 {
    enum E { A(Own, u8), B }
    let mut n = 0u8; let p = &raw mut n;
    { let _x = E::A(Own(3), 1); let _y = Some((Poke(p), 3)); }
    n as u32
}

pub fn case_uninitialised_number() -> u32 {
    let mut m = std::mem::MaybeUninit::<u32>::uninit();
    unsafe { ptr::drop_in_place(m.as_mut_ptr()); }
    1
}
