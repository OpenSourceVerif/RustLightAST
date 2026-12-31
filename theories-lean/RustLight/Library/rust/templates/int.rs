pub fn checked_add(self, rhs: INT) -> Option<INT> {
    if ::std::intrinsics::add_overflows(self, rhs) { None } else { Some(self + rhs) }
}
pub fn checked_sub(self, rhs: INT) -> Option<INT> {
    if ::std::intrinsics::sub_overflows(self, rhs) { None } else { Some(self - rhs) }
}
pub fn checked_mul(self, rhs: INT) -> Option<INT> {
    if ::std::intrinsics::mul_overflows(self, rhs) { None } else { Some(self * rhs) }
}
pub fn checked_div(self, rhs: INT) -> Option<INT> {
    if rhs == 0 || (INT::MIN != 0 && self == INT::MIN && rhs == !0) { None } else { Some(self / rhs) }
}
pub fn checked_rem(self, rhs: INT) -> Option<INT> {
    if rhs == 0 || (INT::MIN != 0 && self == INT::MIN && rhs == !0) { None } else { Some(self % rhs) }
}
pub fn checked_neg(self) -> Option<INT> { (0 as INT).checked_sub(self) }
pub fn checked_shl(self, rhs: u32) -> Option<INT> { if rhs < BITS { Some(self << rhs) } else { None } }
pub fn checked_shr(self, rhs: u32) -> Option<INT> { if rhs < BITS { Some(self >> rhs) } else { None } }
pub fn overflowing_add(self, rhs: INT) -> (INT, bool) {
    (self.wrapping_add(rhs), ::std::intrinsics::add_overflows(self, rhs))
}
pub fn overflowing_sub(self, rhs: INT) -> (INT, bool) {
    (self.wrapping_sub(rhs), ::std::intrinsics::sub_overflows(self, rhs))
}
pub fn overflowing_mul(self, rhs: INT) -> (INT, bool) {
    (self.wrapping_mul(rhs), ::std::intrinsics::mul_overflows(self, rhs))
}
pub unsafe fn unchecked_add(self, rhs: INT) -> INT { unsafe { self.checked_add(rhs).unwrap_unchecked() } }
pub unsafe fn unchecked_sub(self, rhs: INT) -> INT { unsafe { self.checked_sub(rhs).unwrap_unchecked() } }
pub unsafe fn unchecked_mul(self, rhs: INT) -> INT { unsafe { self.checked_mul(rhs).unwrap_unchecked() } }
pub fn wrapping_neg(self) -> INT { (0 as INT).wrapping_sub(self) }
pub fn wrapping_shl(self, rhs: u32) -> INT { self << (rhs % BITS) }
pub fn wrapping_shr(self, rhs: u32) -> INT { self >> (rhs % BITS) }
pub fn rotate_right(self, n: u32) -> INT { self.rotate_left(BITS - n % BITS) }
pub fn count_zeros(self) -> u32 { (!self).count_ones() }
pub fn leading_ones(self) -> u32 { (!self).leading_zeros() }
pub fn trailing_ones(self) -> u32 { (!self).trailing_zeros() }
pub fn pow(self, mut exp: u32) -> INT {
    if exp == 0 { return 1; }
    let mut base: INT = self;
    let mut acc: INT = 1;
    while exp > 1 {
        if exp % 2 == 1 { acc *= base; }
        exp /= 2;
        base *= base;
    }
    acc * base
}
pub fn min(self, other: INT) -> INT { if other < self { other } else { self } }
pub fn max(self, other: INT) -> INT { if other < self { self } else { other } }
pub fn to_ne_bytes(self) -> [u8; SIZE] { unsafe { ::std::mem::transmute::<INT, [u8; SIZE]>(self) } }
pub fn to_le_bytes(self) -> [u8; SIZE] { self.to_ne_bytes() }
pub fn to_be_bytes(self) -> [u8; SIZE] { self.swap_bytes().to_ne_bytes() }
pub fn from_ne_bytes(bytes: [u8; SIZE]) -> INT { unsafe { ::std::mem::transmute::<[u8; SIZE], INT>(bytes) } }
pub fn from_le_bytes(bytes: [u8; SIZE]) -> INT { INT::from_ne_bytes(bytes) }
pub fn from_be_bytes(bytes: [u8; SIZE]) -> INT { INT::from_ne_bytes(bytes).swap_bytes() }
pub fn to_le(self) -> INT { self }
pub fn to_be(self) -> INT { self.swap_bytes() }
pub fn from_le(x: INT) -> INT { x }
pub fn from_be(x: INT) -> INT { x.swap_bytes() }
