// R. accesses and references that are not aligned

#[repr(C, packed)]
struct Packed {
    a: u8,
    b: u32,
}

#[repr(align(16))]
struct Aligned(u8);

#[repr(C)]
struct Pair {
    a: u8,
    b: u32,
}

// A pointer to u32 that is one byte behind an aligned address
fn behind(a: &mut [u32; 2]) -> *mut u32 {
    unsafe { (&raw mut *a as *mut u8).add(1) as *mut u32 }
}

// expect: ub align
pub fn case_read() -> u32 {
    let mut a: [u32; 2] = [1, 2];
    let p: *mut u32 = behind(&mut a);
    unsafe { *p }
}

// expect: ub align
pub fn case_write() -> u32 {
    let mut a: [u32; 2] = [1, 2];
    let p: *mut u32 = behind(&mut a);
    unsafe {
        *p = 5;
    }
    a[0]
}

// expect: ub align
pub fn case_read_method() -> u32 {
    let mut a: [u32; 2] = [1, 2];
    let p: *mut u32 = behind(&mut a);
    unsafe { p.read() }
}

// expect: ub align
pub fn case_write_method() {
    let mut a: [u32; 2] = [1, 2];
    let p: *mut u32 = behind(&mut a);
    unsafe {
        p.write(5);
    }
}

// expect: ub align
pub fn case_volatile() -> u32 {
    let mut a: [u32; 2] = [1, 2];
    let p: *mut u32 = behind(&mut a);
    unsafe { p.read_volatile() }
}

// The reference is wrong, even if it is not used.
// expect: ub align
pub fn case_reference() {
    let mut a: [u32; 2] = [1, 2];
    let p: *mut u32 = behind(&mut a);
    let _r: &u32 = unsafe { &*p };
}

// expect: ub align
pub fn case_mutable_reference() {
    let mut a: [u32; 2] = [1, 2];
    let p: *mut u32 = behind(&mut a);
    let _r: &mut u32 = unsafe { &mut *p };
}

// expect: ub align
pub fn case_box() {
    let mut a: [u32; 2] = [1, 2];
    let p: *mut u32 = behind(&mut a);
    let b: Box<u32> = unsafe { Box::from_raw(p) };
    std::mem::forget(b);
}

// expect: ub align
pub fn case_slice() -> usize {
    let mut a: [u32; 2] = [1, 2];
    let p: *mut u32 = behind(&mut a);
    let s: &[u32] = unsafe { &*std::ptr::slice_from_raw_parts(p, 1) };
    s.len()
}

// expect: ub align
pub fn case_packed_field_through_a_pointer() -> u32 {
    let s: [Packed; 2] = [Packed { a: 1, b: 2 }, Packed { a: 3, b: 4 }];
    let p: *const u32 = &raw const s[0].b;
    let q: *const u32 = &raw const s[1].b;
    unsafe { *p + *q }
}

// The two halves of the array are aligned for u32, one of them not for u64.
// expect: ub align
pub fn case_half_of_the_alignment() -> u64 {
    let a: [u32; 4] = [1, 2, 3, 4];
    let p: *const u32 = &raw const a as *const u32;
    unsafe { *(p as *const u64) + *(p.add(1) as *const u64) }
}

// expect: ub align
pub fn case_field_of_an_unaligned_struct() -> u32 {
    let a: [u32; 4] = [0; 4];
    let p: *const Pair = unsafe { (&raw const a as *const u8).add(2) as *const Pair };
    unsafe { (*p).b }
}

// The field itself would be aligned, but the struct is not.
// expect: ub align
pub fn case_aligned_field_of_an_unaligned_struct() -> u8 {
    let a: [u32; 4] = [0; 4];
    let p: *const Pair = unsafe { (&raw const a as *const u8).add(1) as *const Pair };
    unsafe { (*p).a }
}

// expect: ub align
pub fn case_type_with_a_larger_alignment() {
    let a: [Aligned; 2] = [Aligned(1), Aligned(2)];
    let p: *const Aligned = unsafe { (&raw const a as *const u8).add(8) as *const Aligned };
    let _r: &Aligned = unsafe { &*p };
}

// expect: ub align
pub fn case_no_bytes_but_not_aligned() -> usize {
    let p: *const [u32; 0] = std::ptr::without_provenance(2);
    let a: [u32; 0] = unsafe { *p };
    a.len()
}

// expect: ub align
pub fn case_copy_nonoverlapping() -> u32 {
    let mut a: [u32; 2] = [1, 2];
    let mut x: u32 = 0;
    let p: *mut u32 = behind(&mut a);
    unsafe {
        std::ptr::copy_nonoverlapping(p, &raw mut x, 1);
    }
    x
}

// expect: ub align
pub fn case_number_not_aligned() -> u16 {
    let a: [u16; 2] = [1, 2];
    let n: usize = &raw const a as usize;
    unsafe { *((n + 1) as *const u16) }
}

// The tag was not taken out of the address.
// expect: ub align
pub fn case_tagged_pointer() -> i64 {
    let a: [i64; 2] = [1, 2];
    let p: *const i64 = &raw const a as *const i64;
    let tagged: *const i64 = p.map_addr(|n| n | 1);
    unsafe { *tagged }
}
