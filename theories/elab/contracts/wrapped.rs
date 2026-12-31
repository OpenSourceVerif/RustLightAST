// @isabelle2rust:raw_code_module

use num_bigint::BigInt;
use num_traits::Signed as _;

// Fields stay private so external clients cannot violate Nat's invariant.
#[repr(transparent)]
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Nat(pub(crate) BigInt);

#[repr(transparent)]
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Integer(pub(crate) BigInt);

// Code_Target_Int uses Int as a code constructor and in patterns.
#[repr(transparent)]
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Int(pub(crate) Integer);

macro_rules! wrapper_operations {
    ($name:ident, $payload:ty, $normalize:expr) => {
        impl $name {
            pub const ZERO: Self = Self(<$payload>::ZERO);
            pub fn from_bigint(value: BigInt) -> Self { Self(($normalize)(value)) }
            pub fn into_bigint(self) -> BigInt { self.0.into() }
        }
        impl std::ops::Add for $name {
            type Output = Self;
            fn add(self, rhs: Self) -> Self { Self(self.0 + rhs.0) }
        }
        impl std::ops::Mul for $name {
            type Output = Self;
            fn mul(self, rhs: Self) -> Self { Self(self.0 * rhs.0) }
        }
    };
}
wrapper_operations!(Nat, BigInt, |x: BigInt| if x < BigInt::ZERO { BigInt::ZERO } else { x });
wrapper_operations!(Integer, BigInt, |x: BigInt| x);
wrapper_operations!(Int, Integer, |x: BigInt| Integer::from_bigint(x));
impl From<Integer> for BigInt {
    fn from(value: Integer) -> BigInt { value.0 }
}

impl std::ops::Sub for Nat {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        if self.0 <= rhs.0 { Self::ZERO } else { Self(self.0 - rhs.0) }
    }
}
macro_rules! signed_operations {
    ($name:ident) => {
        impl std::ops::Sub for $name {
            type Output = Self;
            fn sub(self, rhs: Self) -> Self { Self(self.0 - rhs.0) }
        }
        impl std::ops::Neg for $name {
            type Output = Self;
            fn neg(self) -> Self { Self(-self.0) }
        }
        impl std::ops::BitAnd for $name {
            type Output = Self;
            fn bitand(self, rhs: Self) -> Self { Self(self.0 & rhs.0) }
        }
        impl std::ops::BitOr for $name {
            type Output = Self;
            fn bitor(self, rhs: Self) -> Self { Self(self.0 | rhs.0) }
        }
        impl std::ops::BitXor for $name {
            type Output = Self;
            fn bitxor(self, rhs: Self) -> Self { Self(self.0 ^ rhs.0) }
        }
        impl std::ops::Not for $name {
            type Output = Self;
            fn not(self) -> Self { Self(!self.0) }
        }
    };
}
signed_operations!(Int);
signed_operations!(Integer);
