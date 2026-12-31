pub fn saturating_add(self, rhs: INT) -> INT { self.checked_add(rhs).unwrap_or(INT::MAX) }
pub fn saturating_sub(self, rhs: INT) -> INT { self.checked_sub(rhs).unwrap_or(0) }
pub fn saturating_mul(self, rhs: INT) -> INT { self.checked_mul(rhs).unwrap_or(INT::MAX) }
pub fn is_power_of_two(self) -> bool { self.count_ones() == 1 }
pub fn next_power_of_two(self) -> INT {
    let mut p: INT = 1;
    while p < self { p *= 2; }
    p
}
pub fn div_ceil(self, rhs: INT) -> INT { if self % rhs == 0 { self / rhs } else { self / rhs + 1 } }
pub fn next_multiple_of(self, rhs: INT) -> INT { if self % rhs == 0 { self } else { self + (rhs - self % rhs) } }
pub fn abs_diff(self, other: INT) -> INT { if self < other { other - self } else { self - other } }
