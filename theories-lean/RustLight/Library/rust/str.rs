pub unsafe fn from_utf8_unchecked(v: &[u8]) -> &str { unsafe { ::std::mem::transmute::<&[u8], &str>(v) } }
pub unsafe fn from_utf8_unchecked_mut(v: &mut [u8]) -> &mut str { unsafe { &mut *(v as *mut [u8] as *mut str) } }

// `error_len` is 0 if the text ends too early.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Utf8Error { valid_up_to: usize, error_len: usize }
impl Utf8Error {
    pub fn valid_up_to(&self) -> usize { self.valid_up_to }
    pub fn error_len(&self) -> Option<usize> { if self.error_len == 0 { None } else { Some(self.error_len) } }
}

// How many bytes a character has that begins with `b`, and the bounds of the second byte.
pub fn utf8_width(b: u8) -> (usize, u8, u8) {
    if b < 0x80 { (1, 0, 0) }
    else if b < 0xc2 { (0, 0, 0) }
    else if b < 0xe0 { (2, 0x80, 0xbf) }
    else if b < 0xf0 { (3, if b == 0xe0 { 0xa0 } else { 0x80 }, if b == 0xed { 0x9f } else { 0xbf }) }
    else if b < 0xf5 { (4, if b == 0xf0 { 0x90 } else { 0x80 }, if b == 0xf4 { 0x8f } else { 0xbf }) }
    else { (0, 0, 0) }
}
pub fn check_utf8(v: &[u8]) -> Result<(), Utf8Error> {
    let mut i: usize = 0;
    while i < v.len() {
        let (width, low, high): (usize, u8, u8) = ::std::str::utf8_width(v[i]);
        if width == 0 { return Err(Utf8Error { valid_up_to: i, error_len: 1 }); }
        let mut k: usize = 1;
        while k < width {
            if i + k >= v.len() { return Err(Utf8Error { valid_up_to: i, error_len: 0 }); }
            let b: u8 = v[i + k];
            let (low, high): (u8, u8) = if k == 1 { (low, high) } else { (0x80, 0xbf) };
            if b < low || high < b { return Err(Utf8Error { valid_up_to: i, error_len: k }); }
            k += 1;
        }
        i += width;
    }
    Ok(())
}
pub fn from_utf8(v: &[u8]) -> Result<&str, Utf8Error> {
    match ::std::str::check_utf8(v) { Ok(()) => Ok(unsafe { ::std::str::from_utf8_unchecked(v) }), Err(e) => Err(e) }
}
pub fn from_utf8_mut(v: &mut [u8]) -> Result<&mut str, Utf8Error> {
    match ::std::str::check_utf8(v) { Ok(()) => Ok(unsafe { ::std::str::from_utf8_unchecked_mut(v) }), Err(e) => Err(e) }
}

// The character at the start of the text that `iter` still has.
pub struct Chars<'a> { iter: ::std::slice::Iter<'a, u8> }
impl<'a> Iterator for Chars<'a> {
    type Item = char;
    fn next(&mut self) -> Option<char> {
        let first: u8 = match self.iter.next() { Some(b) => *b, None => { return None; } };
        let (width, _, _): (usize, u8, u8) = ::std::str::utf8_width(first);
        if width < 2 { return Some(first as char); }
        let mut c: u32 = first as u32 & (0x7f >> width);
        let mut k: usize = 1;
        while k < width {
            c = c << 6 | (match self.iter.next() { Some(b) => *b, None => 0 }) as u32 & 0x3f;
            k += 1;
        }
        Some(unsafe { ::std::char::from_u32_unchecked(c) })
    }
    fn next_back(&mut self) -> Option<char> {
        let mut c: u32 = 0;
        let mut shift: u32 = 0;
        while let Some(b) = self.iter.next_back() {
            if *b < 0x80 { return Some(*b as char); }
            if *b < 0xc0 { c = c | (*b as u32 & 0x3f) << shift; shift += 6; }
            else {
                let (width, _, _): (usize, u8, u8) = ::std::str::utf8_width(*b);
                return Some(unsafe { ::std::char::from_u32_unchecked(c | (*b as u32 & (0x7f >> width)) << shift) });
            }
        }
        None
    }
    fn size_hint(&self) -> (usize, Option<usize>) { let n: usize = self.iter.len(); ((n + 3) / 4, Some(n)) }
}
impl<'a> Chars<'a> {
    pub fn as_str(&self) -> &'a str { unsafe { ::std::str::from_utf8_unchecked(self.iter.as_slice()) } }
}
pub struct CharIndices<'a> { front: usize, iter: Chars<'a> }
impl<'a> Iterator for CharIndices<'a> {
    type Item = (usize, char);
    fn next(&mut self) -> Option<(usize, char)> {
        let before: usize = self.iter.iter.len();
        match self.iter.next() {
            Some(c) => {
                let i: usize = self.front;
                self.front += before - self.iter.iter.len();
                Some((i, c))
            }
            None => None,
        }
    }
    fn next_back(&mut self) -> Option<(usize, char)> {
        match self.iter.next_back() { Some(c) => Some((self.front + self.iter.iter.len(), c)), None => None }
    }
    fn size_hint(&self) -> (usize, Option<usize>) { self.iter.size_hint() }
}

impl str {
    pub fn len(&self) -> usize { self.as_bytes().len() }
    pub fn is_empty(&self) -> bool { self.len() == 0 }
    pub fn as_bytes(&self) -> &[u8] { unsafe { ::std::mem::transmute::<&str, &[u8]>(self) } }
    pub fn as_ptr(&self) -> *const u8 { self.as_bytes().as_ptr() }
    pub unsafe fn as_bytes_mut(&mut self) -> &mut [u8] { unsafe { &mut *(self as *mut str as *mut [u8]) } }
    pub fn as_mut_ptr(&mut self) -> *mut u8 { self as *mut str as *mut u8 }
    pub fn is_char_boundary(&self, index: usize) -> bool {
        if index == 0 || index == self.len() { true } else if index > self.len() { false }
        else { let b: u8 = self.as_bytes()[index]; b < 0x80 || b >= 0xc0 }
    }
    pub fn split_at_checked(&self, mid: usize) -> Option<(&str, &str)> {
        if !self.is_char_boundary(mid) { return None; }
        let (a, b): (&[u8], &[u8]) = self.as_bytes().split_at(mid);
        Some(unsafe { (::std::str::from_utf8_unchecked(a), ::std::str::from_utf8_unchecked(b)) })
    }
    pub fn split_at(&self, mid: usize) -> (&str, &str) {
        match self.split_at_checked(mid) { Some(pair) => pair, None => panic!("failed to slice string") }
    }
    pub fn split_at_mut_checked(&mut self, mid: usize) -> Option<(&mut str, &mut str)> {
        if !self.is_char_boundary(mid) { return None; }
        unsafe {
            let (a, b): (&mut [u8], &mut [u8]) = self.as_bytes_mut().split_at_mut(mid);
            Some((::std::str::from_utf8_unchecked_mut(a), ::std::str::from_utf8_unchecked_mut(b)))
        }
    }
    pub fn split_at_mut(&mut self, mid: usize) -> (&mut str, &mut str) {
        match self.split_at_mut_checked(mid) { Some(pair) => pair, None => panic!("failed to slice string") }
    }
    pub fn chars(&self) -> Chars<'_> { Chars { iter: self.as_bytes().iter() } }
    pub fn char_indices(&self) -> CharIndices<'_> { CharIndices { front: 0, iter: self.chars() } }
    pub fn is_ascii(&self) -> bool { self.as_bytes().iter().all(|b: &u8| *b < 0x80) }
    pub fn make_ascii_uppercase(&mut self) {
        for b in unsafe { self.as_bytes_mut() } { if *b >= 0x61 && *b <= 0x7a { *b -= 0x20; } }
    }
    pub fn make_ascii_lowercase(&mut self) {
        for b in unsafe { self.as_bytes_mut() } { if *b >= 0x41 && *b <= 0x5a { *b += 0x20; } }
    }
    pub fn to_string(&self) -> String { String::from(self) }
    pub fn to_owned(&self) -> String { String::from(self) }
    pub fn into_boxed_bytes(self: Box<str>) -> Box<[u8]> { unsafe { ::std::mem::transmute::<Box<str>, Box<[u8]>>(self) } }
    pub fn into_string(self: Box<str>) -> String { unsafe { String::from_utf8_unchecked(self.into_boxed_bytes().into_vec()) } }
}
