// The order of the fields of a struct: an enum that has used up its niche has none.
pub struct S { a: Option<&'static u8>, b: u64, c: (u64, char) }

pub struct T { a: Option<std::ptr::NonNull<u8>>, b: [i32; 2], c: (u64, bool) }

pub struct U { b: u64, a: Option<&'static u8>, c: (u64, char) }

// expect: usize 0
pub fn case_offset_a() -> usize { std::mem::offset_of!(S, a) }

// expect: usize 8
pub fn case_offset_b() -> usize { std::mem::offset_of!(S, b) }

// expect: u64 7
pub fn case_read() -> u64 {
    let x: S = S { a: None, b: 7, c: (1, 'a') };
    unsafe { *(&raw const x as *const u64).add(1) }
}

// expect: usize 0
pub fn case_non_null() -> usize { std::mem::offset_of!(T, a) }

// expect: usize 8
pub fn case_other_order() -> usize { std::mem::offset_of!(U, a) }
