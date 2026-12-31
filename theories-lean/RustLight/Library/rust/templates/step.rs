impl ::std::cmp::PartialEq for INT { fn eq(&self, other: &INT) -> bool { *self == *other } }
impl ::std::cmp::Eq for INT {}
ORDERED
impl ::std::iter::Step for INT {
    fn forward(start: INT, count: usize) -> INT { start + count as INT }
    fn backward(start: INT, count: usize) -> INT { start - count as INT }
    fn steps_between(start: INT, end: INT) -> usize { (end as usize).wrapping_sub(start as usize) }
}
impl ::std::ops::Not for INT { fn not(self) -> INT { !self } }
impl ::std::string::ToString for INT {
    fn to_string(&self) -> String {
        let mut digits: Vec<u8> = Vec::new();
        let mut n: INT = *self;
        loop {
            let d: INT = n % 10;
            digits.push(b'0' + (if d < 0 { 0 - d } else { d }) as u8);
            n /= 10;
            if n == 0 { break; }
        }
        if *self < 0 { digits.push(b'-'); }
        digits.reverse();
        unsafe { String::from_utf8_unchecked(digits) }
    }
}
