// Parts of a string literal lead to the same storage.
// Miri: 104, Lean: ub bounds
pub fn case_str() -> u32 {
    let s: &str = &"hello"[1..3];
    unsafe { *s.as_ptr().sub(1) as u32 }
}

pub fn case_bytes() -> u32 {
    let t: &'static [u8] = b"hello";
    let s: &[u8] = &t[1..3];
    let p: *const u8 = s.as_ptr();
    unsafe { *p.sub(1) as u32 + *p.add(3) as u32 }
}

pub fn case_string() -> u32 {
    let t: String = String::from("hello");
    let s: &str = &t[1..3];
    unsafe { *s.as_ptr().sub(1) as u32 }
}

pub fn case_half() -> u64 {
    unsafe {
        let s: &'static str = "abcd";
        let q: &[u8] = &*(s as *const str as *const [u8]);
        let (a, b): (&[u8], &[u8]) = q.split_at(2);
        *b.as_ptr().sub(1) as u64 + a.len() as u64
    }
}
