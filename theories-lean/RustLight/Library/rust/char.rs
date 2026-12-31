impl char {
    pub fn len_utf8(self) -> usize {
        let c: u32 = self as u32;
        if c < 0x80 { 1 } else if c < 0x800 { 2 } else if c < 0x10000 { 3 } else { 4 }
    }
    pub fn is_ascii(&self) -> bool { (*self as u32) < 0x80 }
}
pub fn from_u32(i: u32) -> Option<char> {
    if i >= 0x110000 || (i >= 0xd800 && i < 0xe000) { None } else { Some(unsafe { ::std::char::from_u32_unchecked(i) }) }
}
pub unsafe fn from_u32_unchecked(i: u32) -> char { unsafe { ::std::mem::transmute::<u32, char>(i) } }
