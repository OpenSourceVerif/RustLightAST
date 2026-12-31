pub fn saturating_add(self, rhs: INT) -> INT {
    self.checked_add(rhs).unwrap_or(if rhs < 0 { INT::MIN } else { INT::MAX })
}
pub fn saturating_sub(self, rhs: INT) -> INT {
    self.checked_sub(rhs).unwrap_or(if rhs < 0 { INT::MAX } else { INT::MIN })
}
pub fn saturating_mul(self, rhs: INT) -> INT {
    self.checked_mul(rhs).unwrap_or(if (self < 0) == (rhs < 0) { INT::MAX } else { INT::MIN })
}
pub fn abs(self) -> INT { if self < 0 { -self } else { self } }
pub fn wrapping_abs(self) -> INT { if self < 0 { self.wrapping_neg() } else { self } }
pub fn unsigned_abs(self) -> UNSIGNED { self.wrapping_abs() as UNSIGNED }
pub fn signum(self) -> INT { if self < 0 { -1 } else if self == 0 { 0 } else { 1 } }
pub fn is_positive(self) -> bool { self > 0 }
pub fn is_negative(self) -> bool { self < 0 }
pub fn abs_diff(self, other: INT) -> UNSIGNED {
    if self < other { (other as UNSIGNED).wrapping_sub(self as UNSIGNED) }
    else { (self as UNSIGNED).wrapping_sub(other as UNSIGNED) }
}
pub fn rem_euclid(self, rhs: INT) -> INT {
    let r: INT = self % rhs;
    if r < 0 { r.wrapping_add(rhs.wrapping_abs()) } else { r }
}
pub fn checked_abs(self) -> Option<INT> { if self < 0 { self.checked_neg() } else { Some(self) } }
