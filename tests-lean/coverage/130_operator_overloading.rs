// 130. Traits / Standard Trait / Operator Overloading: impl Add for P, impl Index<usize> for M, impl Neg for P

use std::ops::{Add, AddAssign, Index, Neg};
#[derive(Clone, Copy)]
struct P(i32, i32);

impl Add for P {
    type Output = P;
    fn add(self, o: P) -> P {
        P(self.0 + o.0, self.1 + o.1)
    }
}

impl AddAssign for P {
    fn add_assign(&mut self, o: P) {
        *self = *self + o;
    }
}

impl Neg for P {
    type Output = P;
    fn neg(self) -> P {
        P(-self.0, -self.1)
    }
}

impl Index<usize> for P {
    type Output = i32;
    fn index(&self, i: usize) -> &i32 {
        if i == 0 { &self.0 } else { &self.1 }
    }
}

pub fn case_operators() -> i32 {
    let mut p = P(1, 2) + P(3, 4);
    p += -P(1, 1);
    p[0] * 10 + p[1]
}
