// @isabelle2rust:raw_code_module

use num_bigint::BigInt;
use num_traits::Signed;

pub type Integer = BigInt;
pub type Nat = BigInt;

pub fn natural(x: Integer) -> Nat { x.max(BigInt::ZERO) }
pub fn subtract(x: Nat, y: Nat) -> Nat { if x >= y { x - y } else { Nat::ZERO } }
pub fn absolute(x: Integer) -> Integer { x.abs() }
pub fn double(x: Integer) -> Integer { x << 1usize }

pub fn unsigned(x: Nat, y: Nat) -> (Nat, Nat) {
    if y == Nat::ZERO { (Nat::ZERO, x) } else { (&x / &y, x % y) }
}
pub fn magnitudes(x: Integer, y: Integer) -> (Integer, Integer) { floor(x.abs(), y.abs()) }
pub fn floor(x: Integer, y: Integer) -> (Integer, Integer) {
    if y == BigInt::ZERO { return (BigInt::ZERO, x); }
    let q = &x / &y;
    let r = x % &y;
    if r != BigInt::ZERO && r.sign() != y.sign() { (q - 1, r + y) } else { (q, r) }
}

