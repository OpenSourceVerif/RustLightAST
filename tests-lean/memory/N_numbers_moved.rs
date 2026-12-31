// Pointers made from numbers, moved to another storage.
use std::ptr;

pub fn case_far_away_and_back() -> i32 {
    let x = 3i32; let p = &raw const x;
    let n = p.wrapping_offset(128).expose_provenance();
    let q = ptr::with_exposed_provenance::<i32>(n).wrapping_offset(-128);
    unsafe { *q }
}

pub fn case_from_one_to_the_other() -> i32 {
    let x = 0i32; let y = 1i32;
    let n = (&raw const x).expose_provenance(); let m = (&raw const y).expose_provenance();
    let q = ptr::with_exposed_provenance::<i32>(m).with_addr(n);
    unsafe { *q }
}

pub fn case_by_steps_to_the_other() -> i32 {
    let x = 5i32; let y = 1i32;
    let n = (&raw const x) as usize; let m = (&raw const y) as usize;
    let q = m as *const u8;
    let q = if n > m { q.wrapping_add(n - m) } else { q.wrapping_sub(m - n) };
    unsafe { *(q as *const i32) }
}

pub fn case_null_moved_to_a_storage() -> i32 {
    let x = 5i32;
    let n = (&raw const x).expose_provenance();
    let q = ptr::with_exposed_provenance::<i32>(0).with_addr(n);
    unsafe { *q }
}

pub fn case_exposed_later() -> i32 {
    let x = 5i32;
    let n = (&raw const x).addr();
    let q = n as *const i32;
    let _ = (&raw const x).expose_provenance();
    unsafe { *q }
}

pub fn case_write_through_a_moved_number() -> i32 {
    let mut a = [1i32, 2, 3];
    let n = (&raw mut a) as usize + 400;
    let q = (n as *mut i32).wrapping_sub(99);
    unsafe { *q = 7; q.sub(1).write(4); }
    a[0] * 100 + a[1] * 10 + a[2]
}

pub fn case_box_from_a_number() -> i32 {
    let p = Box::into_raw(Box::new(9i32));
    let n = p as usize;
    let q = (n + 8) as *mut i32;
    let b = unsafe { Box::from_raw(q.wrapping_byte_sub(8)) };
    *b
}

pub fn case_slice_from_a_number() -> i32 {
    let a = [1i32, 2, 3];
    let n = a.as_ptr() as usize + 64;
    let q = (n as *const i32).wrapping_sub(16);
    let s = unsafe { std::slice::from_raw_parts(q, 3) };
    s[0] * 100 + s[1] * 10 + s[2]
}

pub fn case_free_by_a_number() -> i32 {
    use std::alloc::{alloc, dealloc, Layout};
    let l = Layout::new::<u64>();
    unsafe { let p = alloc(l); let n = p as usize; dealloc(n as *mut u8, l); }
    3
}

pub fn case_distance_from_a_number() -> isize {
    let a = [0i32; 5];
    let end = a.as_ptr().wrapping_add(5);
    let q = ptr::with_exposed_provenance::<i32>(end.expose_provenance());
    unsafe { q.offset_from(a.as_ptr()) }
}

pub fn case_unit_out_of_bounds() -> u32 {
    let b = Box::new(1i32); let p = (&raw const *b).cast_mut() as *mut ();
    let p = p.wrapping_byte_add(2);
    unsafe { *p = (); let _u = *p; p.copy_from(&(), 1); p.write_bytes(0, 1); let _ = p.offset(1); }
    let q = p; drop(b);
    unsafe { q.read(); q.write(()); let _ = q.add(3); }
    4
}
