// The bytes in UTF-8.
#[derive(Clone)]
pub struct String { vec: Vec<u8> }

impl String {
    pub fn new() -> String { String { vec: Vec::new() } }
    pub fn with_capacity(capacity: usize) -> String { String { vec: Vec::with_capacity(capacity) } }
    pub fn from(s: &str) -> String { ::std::convert::string_str(s) }
    pub unsafe fn from_raw_parts(buf: *mut u8, length: usize, capacity: usize) -> String {
        unsafe { String { vec: Vec::from_raw_parts(buf, length, capacity) } }
    }
    pub unsafe fn as_mut_vec(&mut self) -> &mut Vec<u8> { &mut self.vec }
    pub fn as_mut_ptr(&mut self) -> *mut u8 { self.vec.as_mut_ptr() }
    pub fn push_str(&mut self, string: &str) {
        self.vec.extend_from_slice(string.as_bytes());
    }
    pub fn push(&mut self, ch: char) {
        let c: u32 = ch as u32;
        if c < 0x80 { self.vec.push(c as u8); return; }
        if c < 0x800 { self.vec.push((0xc0 + c / 0x40) as u8); }
        else {
            if c < 0x10000 { self.vec.push((0xe0 + c / 0x1000) as u8); }
            else {
                self.vec.push((0xf0 + c / 0x40000) as u8);
                self.vec.push((0x80 + c / 0x1000 % 0x40) as u8);
            }
            self.vec.push((0x80 + c / 0x40 % 0x40) as u8);
        }
        self.vec.push((0x80 + c % 0x40) as u8);
    }
    pub fn len(&self) -> usize { self.vec.len() }
    pub fn capacity(&self) -> usize { self.vec.capacity() }
    pub fn is_empty(&self) -> bool { self.vec.is_empty() }
    pub fn clear(&mut self) { self.vec.clear(); }
    pub fn as_str(&self) -> &str { unsafe { ::std::mem::transmute::<&[u8], &str>(self.vec.as_slice()) } }
    pub fn into_bytes(self) -> Vec<u8> { self.vec }
    pub fn into_boxed_str(self) -> Box<str> {
        unsafe { ::std::mem::transmute::<Box<[u8]>, Box<str>>(self.vec.into_boxed_slice()) }
    }
    pub unsafe fn from_utf8_unchecked(bytes: Vec<u8>) -> String { String { vec: bytes } }
    pub fn from_utf8(vec: Vec<u8>) -> Result<String, FromUtf8Error> {
        match ::std::str::check_utf8(vec.as_slice()) {
            Ok(()) => Ok(String { vec }),
            Err(error) => Err(FromUtf8Error { bytes: vec, error }),
        }
    }
    pub fn into_raw_parts(self) -> (*mut u8, usize, usize) { self.vec.into_raw_parts() }
    pub fn as_mut_str(&mut self) -> &mut str { unsafe { ::std::str::from_utf8_unchecked_mut(self.vec.as_mut_slice()) } }
    pub fn reserve(&mut self, additional: usize) { self.vec.reserve(additional); }
    pub fn shrink_to_fit(&mut self) { self.vec.shrink_to_fit(); }
    pub fn leak<'a>(self) -> &'a mut str { unsafe { ::std::str::from_utf8_unchecked_mut(self.vec.leak()) } }
    pub fn truncate(&mut self, new_len: usize) {
        if new_len <= self.len() {
            assert!(self.is_char_boundary(new_len));
            self.vec.truncate(new_len);
        }
    }
    pub fn pop(&mut self) -> Option<char> {
        let ch: char = match self.as_str().chars().next_back() { Some(ch) => ch, None => { return None; } };
        let newlen: usize = self.len() - ch.len_utf8();
        unsafe { self.vec.set_len(newlen); }
        Some(ch)
    }
    pub fn remove(&mut self, idx: usize) -> char {
        let ch: char = match self.as_str().split_at(idx).1.chars().next() {
            Some(ch) => ch,
            None => panic!("cannot remove a char from the end of a string"),
        };
        let next: usize = idx + ch.len_utf8();
        let len: usize = self.len();
        unsafe {
            let from: *const u8 = self.vec.as_ptr().add(next);
            ::std::ptr::copy(from, self.vec.as_mut_ptr().add(idx), len - next);
            self.vec.set_len(len - (next - idx));
        }
        ch
    }
    pub fn insert(&mut self, idx: usize, ch: char) {
        let mut text: String = String::new();
        text.push(ch);
        self.insert_str(idx, text.as_str());
    }
    pub fn insert_str(&mut self, idx: usize, string: &str) {
        assert!(self.is_char_boundary(idx));
        let (len, amt): (usize, usize) = (self.len(), string.len());
        self.vec.reserve(amt);
        unsafe {
            let from: *const u8 = self.vec.as_ptr().add(idx);
            ::std::ptr::copy(from, self.vec.as_mut_ptr().add(idx + amt), len - idx);
            ::std::ptr::copy_nonoverlapping(string.as_ptr(), self.vec.as_mut_ptr().add(idx), amt);
            self.vec.set_len(len + amt);
        }
    }
    pub fn split_off(&mut self, at: usize) -> String {
        assert!(self.is_char_boundary(at));
        String { vec: self.vec.split_off(at) }
    }
}
#[derive(PartialEq, Eq, Debug, Clone)]
pub struct FromUtf8Error { bytes: Vec<u8>, error: ::std::str::Utf8Error }
impl FromUtf8Error {
    pub fn as_bytes(&self) -> &[u8] { self.bytes.as_slice() }
    pub fn into_bytes(self) -> Vec<u8> { self.bytes }
    pub fn utf8_error(&self) -> ::std::str::Utf8Error { self.error }
}

impl ::std::ops::Deref for String {
    type Target = str;
    fn deref(&self) -> &str { self.as_str() }
}
impl ::std::ops::DerefMut for String { fn deref_mut(&mut self) -> &mut str { self.as_mut_str() } }
impl Default for String { fn default() -> String { String::new() } }

pub trait ToString { fn to_string(&self) -> String; }
impl ToString for str { fn to_string(&self) -> String { String::from(self) } }
impl ToString for String { fn to_string(&self) -> String { self.clone() } }
impl ToString for char { fn to_string(&self) -> String { ::std::convert::string_char(*self) } }
impl ToString for bool { fn to_string(&self) -> String { String::from(if *self { "true" } else { "false" }) } }
impl<T: ?Sized + ToString> ToString for &T { fn to_string(&self) -> String { (**self).to_string() } }
impl<T: ?Sized + ToString> ToString for &mut T { fn to_string(&self) -> String { (**self).to_string() } }
impl<T: ?Sized + ToString> ToString for Box<T> { fn to_string(&self) -> String { (**self).to_string() } }
impl<T: ?Sized + ToString> ToString for ::std::rc::Rc<T> { fn to_string(&self) -> String { (**self).to_string() } }
