// References to something without bytes have the address that they were made from.
pub struct Z;

pub fn case_number() -> usize {
    let r: &Z = unsafe { &*(16 as *const Z) };
    &raw const *r as usize
}

pub fn case_inside() -> usize {
    let x: [u32; 3] = [1, 2, 3];
    let p: *const u32 = &raw const x as *const u32;
    let r: &[u32; 0] = unsafe { &*(p.add(3) as *const [u32; 0]) };
    let q: *const u32 = r.as_ptr();
    let e: &[u32] = &x[3..];
    (q as usize - p as usize) * 100 + (e.as_ptr() == q) as usize
}

pub fn case_slice() -> bool {
    let p: std::ptr::NonNull<u64> = std::ptr::NonNull::dangling();
    let s: &[u64] = unsafe { std::slice::from_raw_parts(p.as_ptr(), 0) };
    s.as_ptr() == p.as_ptr().cast_const()
}

pub fn case_box() -> bool {
    let b: Box<[u16; 0]> = Box::new([]);
    let p: *const [u16; 0] = &raw const *b;
    let q: *const [u16; 0] = &*b;
    p == q && p as usize == 2
}

pub fn case_storage_and_nothing() -> u32 {
    let x: [u32; 3] = [1, 2, 3];
    let n: usize = &raw const x as usize;
    let r: &Z = unsafe { &*((n + 4) as *const Z) };
    let m: usize = &raw const *r as usize;
    unsafe { *(m as *const u32) }
}

pub fn case_distance() -> isize {
    let a: *const u8 = 7 as *const u8;
    let r: &() = unsafe { &*(7 as *const ()) };
    unsafe { a.offset_from(&raw const *r as *const u8) }
}
