// Pointers into a value that is lent to the function that drops it.
use std::cell::Cell;

use std::ptr;

struct Poke(*mut u8);

impl Drop for Poke { fn drop(&mut self) { if !self.0.is_null() { unsafe { *self.0 += 1; } } } }

struct Own(u32);

impl Drop for Own { fn drop(&mut self) { self.0 += 1; } }

// expect: ub alias
pub fn case_neighbour_in_a_struct() -> u8 {
    struct S { a: Poke, b: u8 }
    let mut s = S { a: Poke(ptr::null_mut()), b: 4 };
    let p = &raw mut s;
    unsafe { (*p).a.0 = &raw mut (*p).b; ptr::drop_in_place(p); (*p).b }
}

// expect: ub alias
pub fn case_at_the_end_of_a_scope() -> u8 {
    struct S { a: Poke, b: u8 }
    {
        let mut s = S { a: Poke(ptr::null_mut()), b: 4 };
        let p = &raw mut s;
        unsafe { (*p).a.0 = &raw mut (*p).b; }
    }
    1
}

// expect: ub alias
pub fn case_peek_and_then_change() -> u32 {
    struct S { a: Peek2, b: Own }
    struct Peek2(*const u32);
    impl Drop for Peek2 { fn drop(&mut self) { unsafe { let _x = *self.0; } } }
    let mut s = std::mem::ManuallyDrop::new(S { a: Peek2(ptr::null()), b: Own(4) });
    let p = &raw mut *s;
    unsafe { (*p).a.0 = &raw const (*p).b.0; ptr::drop_in_place(p); (*p).b.0 }
}

// expect: ub alias
pub fn case_other_element_of_a_vec() -> u32 {
    let mut v: Vec<Poke> = vec![Poke(ptr::null_mut()), Poke(ptr::null_mut())];
    let p = v.as_mut_ptr();
    unsafe { (*p).0 = p.add(1) as *mut u8; }
    drop(v);
    1
}

// expect: ub alias
pub fn case_other_part_of_a_box() -> u32 {
    let b = Box::new((Poke(ptr::null_mut()), 5u8));
    let p = Box::into_raw(b);
    unsafe { (*p).0.0 = &raw mut (*p).1; drop(Box::from_raw(p)); }
    1
}

// expect: ub align
pub fn case_not_aligned() -> u32 {
    #[repr(C)] struct S { a: Own, b: u32 }
    let mut m = [0u32; 4];
    let p = (&raw mut m).cast::<u8>().wrapping_add(1).cast::<S>();
    unsafe { ptr::drop_in_place(p); }
    1
}

// expect: ub align
pub fn case_nothing_to_drop() -> u32 {
    let mut m = [0u32; 4];
    let p = (&raw mut m).cast::<u8>().wrapping_add(1).cast::<u32>();
    unsafe { ptr::drop_in_place(p.wrapping_byte_add(3)); ptr::drop_in_place(p); }
    1
}

// expect: ub null
pub fn case_nothing_at_null() -> u32 {
    unsafe { ptr::drop_in_place(ptr::null_mut::<u32>()); }
    1
}

// expect: ub bounds
pub fn case_nothing_outside() -> u32 {
    let mut m = [0u32; 4];
    unsafe { ptr::drop_in_place(m.as_mut_ptr().wrapping_add(4)); }
    1
}

// expect: ub alias
pub fn case_nothing_through_a_shared_reference() -> u32 {
    let m = 4u32;
    let r = &m; let p = r as *const u32 as *mut u32;
    unsafe { ptr::drop_in_place(p); p.write(5); }
    m
}
