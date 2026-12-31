// Two rules are broken; which one is reported. For a read, a write and a new reference: is it read-only (for a write),
// null and dangling, the bounds, the borrows, the alignment, the value.
use std::ptr;

fn at() -> [u32; 2] { [1, 2] }
static ONE: u32 = 1;

// Reads, writes and references: the bounds come before the alignment.

// expect: ub bounds
pub fn case_deref_read() -> u32 { let x: [u32; 2] = at(); let p: *const u8 = &raw const x as *const u8; unsafe { *(p.wrapping_add(6) as *const u32) } }

// expect: ub bounds
pub fn case_method_read() -> u32 { let x: [u32; 2] = at(); let p: *const u8 = &raw const x as *const u8; unsafe { (p.wrapping_add(6) as *const u32).read() } }

// expect: ub bounds
pub fn case_volatile() -> u32 { let x: [u32; 2] = at(); let p: *const u8 = &raw const x as *const u8; unsafe { (p.wrapping_add(6) as *const u32).read_volatile() } }

// expect: ub bounds
pub fn case_deref_write() -> u32 { let mut x: [u32; 2] = at(); let p: *mut u8 = &raw mut x as *mut u8; unsafe { *(p.wrapping_add(6) as *mut u32) = 1; } 0 }

// expect: ub bounds
pub fn case_method_write() -> u32 { let mut x: [u32; 2] = at(); let p: *mut u8 = &raw mut x as *mut u8; unsafe { (p.wrapping_add(6) as *mut u32).write(1); } 0 }

// expect: ub bounds
pub fn case_shared_ref() -> u32 { let x: [u32; 2] = at(); let p: *const u8 = &raw const x as *const u8; unsafe { let _r: &u32 = &*(p.wrapping_add(6) as *const u32); } 0 }

// expect: ub bounds
pub fn case_mut_ref() -> u32 { let mut x: [u32; 2] = at(); let p: *mut u8 = &raw mut x as *mut u8; unsafe { let _r: &mut u32 = &mut *(p.wrapping_add(6) as *mut u32); } 0 }

// expect: ub bounds
pub fn case_slice_ref() -> u32 { let x: [u32; 2] = at(); let p: *const u8 = &raw const x as *const u8; unsafe { let _r: &[u32] = std::slice::from_raw_parts(p.wrapping_add(6) as *const u32, 1); } 0 }

// expect: ub bounds
pub fn case_replace() -> u32 { let mut x: [u32; 2] = at(); let p: *mut u8 = &raw mut x as *mut u8; unsafe { ptr::replace(p.wrapping_add(6) as *mut u32, 1); } 0 }

// The borrows come before the alignment, too.

// expect: ub alias
pub fn case_misaligned_and_alias() -> u32 { let mut x: [u32; 2] = at(); let q: *mut [u32; 2] = &raw mut x; unsafe { let p: *mut u8 = &raw mut *(&mut *q) as *mut u8; *q = [3, 4]; *(p.wrapping_add(2) as *mut u32) } }

// expect: ub alias
pub fn case_ref_misaligned_and_alias() -> u32 { let mut x: [u32; 2] = at(); let q: *mut [u32; 2] = &raw mut x; unsafe { let p: *mut u8 = &raw mut *(&mut *q) as *mut u8; *q = [3, 4]; let _r: &u32 = &*(p.wrapping_add(2) as *mut u32); 0 } }

// Whether it is read-only comes before all of them for a write ...

// expect: ub readonly
pub fn case_static_far() -> u32 { unsafe { *(&raw const ONE as *mut u32).wrapping_add(1) = 1; } 0 }

// expect: ub readonly
pub fn case_static_misaligned() -> u32 { unsafe { *((&raw const ONE as *mut u8).wrapping_add(1) as *mut u32) = 1; } 0 }

// expect: ub readonly
pub fn case_static_fill_far() -> u32 { unsafe { (&raw const ONE as *mut u32).wrapping_add(1).write_bytes(0, 1); } 0 }

// ... but after the bounds for a copy.

// expect: ub bounds
pub fn case_static_copy_far() -> u32 { let y: u32 = 1; unsafe { ptr::copy(&raw const y, (&raw const ONE as *mut u32).wrapping_add(1), 1); } 0 }

// The functions that copy look at the alignment of both pointers first.

// expect: ub align
pub fn case_copy_src() -> u32 { let x: [u32; 2] = at(); let mut y: u32 = 0; let p: *const u8 = &raw const x as *const u8; unsafe { ptr::copy(p.wrapping_add(6) as *const u32, &raw mut y, 1); } 0 }

// expect: ub align
pub fn case_copy_dst() -> u32 { let mut x: [u32; 2] = at(); let y: u32 = 0; let p: *mut u8 = &raw mut x as *mut u8; unsafe { ptr::copy(&raw const y, p.wrapping_add(6) as *mut u32, 1); } 0 }

// expect: ub align
pub fn case_swap() -> u32 { let mut x: [u32; 2] = at(); let mut y: u32 = 0; let p: *mut u8 = &raw mut x as *mut u8; unsafe { ptr::swap(p.wrapping_add(6) as *mut u32, &raw mut y); } 0 }

// expect: ub align
pub fn case_copy_src_far_dst_misaligned() -> u32 { let mut x: [u32; 2] = at(); let y: u32 = 0; let p: *mut u8 = &raw mut x as *mut u8; unsafe { ptr::copy((&raw const y).wrapping_add(1), p.wrapping_add(2) as *mut u32, 1); } 0 }

// expect: ub dangling
pub fn case_misaligned_and_dangling() -> u32 { let p: *mut u8 = Box::into_raw(Box::new(at())) as *mut u8; unsafe { drop(Box::from_raw(p as *mut [u32; 2])); *(p.wrapping_add(2) as *mut u32) } }

// expect: ub null
pub fn case_misaligned_null() -> u32 { unsafe { *(2usize as *const u32) } }

// Also if the misaligned pointer is a number that is in no storage.
// expect: ub align
pub fn case_copy_number() -> u32 {
    let x: [u32; 4] = [1; 4];
    let mut y: u32 = 0;
    let n: usize = &raw const x as usize;
    unsafe { ptr::copy((n + 30) as *const u32, &raw mut y, 1); }
    y
}
