// Text as bytes: what is checked, and what `unsafe` leaves out.
fn total(s: &str) -> u32 {
    let mut n = 0u32;
    for b in s.as_bytes() { n = n.wrapping_mul(31).wrapping_add(*b as u32); }
    n
}

pub fn case_from_utf8() -> (usize, bool, usize) {
    let good = std::str::from_utf8(&[0x61, 0xc3, 0xa9, 0xe2, 0x82, 0xac, 0xf0, 0x9f, 0x99, 0x82]).unwrap();
    let bad = std::str::from_utf8(&[0x61, 0xc3, 0x28]);
    let e = bad.err().unwrap();
    (good.len(), e.error_len() == None, e.valid_up_to())
}

pub fn case_utf8_errors() -> (u32, u32) {
    let cut = std::str::from_utf8(&[0xe2, 0x82]).err().unwrap();
    let mut n = 0;
    for bytes in [&[0xffu8][..], &[0xc0, 0x80], &[0xe0, 0x80, 0x80], &[0xed, 0xa0, 0x80], &[0xe2, 0x82, 0x41], &[0xf0, 0x9f, 0x99], &[0xf4, 0x90, 0x80, 0x80]] {
        let e = std::str::from_utf8(bytes).err().unwrap();
        n = n * 10 + match e.error_len() { Some(k) => k as u32, None => 0 };
    }
    (n, cut.valid_up_to() as u32)
}

pub fn case_chars() -> (u32, u32, usize) {
    let s = "a\u{e9}\u{20ac}\u{1f642}b";
    let mut n = 0u32;
    for c in s.chars() { n = n.wrapping_mul(7).wrapping_add(c as u32); }
    let mut back = 0u32;
    for c in s.chars().rev() { back = back.wrapping_mul(7).wrapping_add(c as u32); }
    (n, back, s.chars().count())
}

pub fn case_char_indices() -> usize {
    let mut n = 0;
    for (i, c) in "a\u{e9}\u{20ac}b".char_indices() { n = n * 10 + i + c.len_utf8(); }
    n
}

pub fn case_split() -> (u32, u32, bool) {
    let s = "ab\u{e9}cd";
    let (a, b) = s.split_at(4);
    (total(a), total(b), s.split_at_checked(3).is_none())
}

pub fn case_split_mut() -> u32 {
    let mut s = String::from("hello");
    let (a, b) = s.as_mut_str().split_at_mut(2);
    a.make_ascii_uppercase();
    b.make_ascii_uppercase();
    b.make_ascii_lowercase();
    total(&s)
}

pub fn case_bytes_mut() -> u32 {
    let mut s = String::from("abc");
    unsafe { s.as_bytes_mut()[1] = b'X'; }
    let p = s.as_mut_ptr();
    unsafe { *p.add(2) = b'Y'; }
    total(&s)
}

pub fn case_edit() -> (u32, u32, u32) {
    let mut s = String::from("h\u{e9}llo");
    let c = s.remove(1);
    s.insert(1, 'e');
    s.insert_str(5, "\u{20ac}!");
    let last = s.pop().unwrap();
    let euro = s.pop().unwrap();
    (total(&s), c as u32, last as u32 + euro as u32)
}

pub fn case_truncate_and_split_off() -> (u32, u32) {
    let mut s = String::from("one two three");
    let t = s.split_off(4);
    s.truncate(3);
    (total(&s), total(&t))
}

pub fn case_truncate_inside_a_character() {
    let mut s = String::from("\u{e9}");
    s.truncate(1);
}

pub fn case_raw_parts() -> (u32, usize) {
    let mut s = String::with_capacity(8);
    s.push_str("abc");
    let (p, len, capacity) = s.into_raw_parts();
    unsafe {
        p.add(len).write(b'd');
        let s = String::from_raw_parts(p, len + 1, capacity);
        (total(&s), s.capacity())
    }
}

pub fn case_capacity_of_push_str() -> (usize, usize) {
    let mut s = String::new();
    s.push_str("0123456789");
    let a = s.capacity();
    s.push('x');
    (a, s.capacity())
}

pub fn case_from_utf8_gives_back() -> (bool, usize) {
    let v = vec![0x61, 0xff, 0x62];
    let e = String::from_utf8(v).err().unwrap();
    (e.utf8_error().valid_up_to() == 1, e.into_bytes().len())
}

pub fn case_leak() -> u32 {
    let s: &'static mut str = String::from("xyz").leak();
    s.make_ascii_uppercase();
    let n = total(s);
    unsafe { drop(Box::from_raw(s as *mut str)); }
    n
}
