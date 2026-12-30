// Each executable is linked to an unchanged P1 library, with its original lock.
use std::io::{self, BufRead};
use std::panic::{AssertUnwindSafe, catch_unwind};

fn scalar(v: impl std::fmt::Display) -> String {
    format!("value {v}")
}
fn pair((q, r): (impl std::fmt::Display, impl std::fmt::Display)) -> String {
    format!("pair {q} {r}")
}
fn truth(v: bool) -> String {
    format!("bool {}", u8::from(v))
}

#[cfg(profile = "peano")]
mod nums {
    use isabelle_exported::Arith::Nat;
    pub fn nat(x: &str) -> Nat {
        (0..x.parse::<usize>().unwrap()).fold(Nat::ZeroNat, |n, _| Nat::Suc(Box::new(n)))
    }
    pub fn decode(mut n: Nat) -> usize {
        let mut i = 0;
        while let Nat::Suc(p) = n {
            n = *p;
            i += 1;
        }
        i
    }
}
#[cfg(profile = "bigint")]
mod nums {
    use isabelle_exported::Rust_Source_BigInt::*;
    use num_bigint::BigInt;
    pub fn nat(x: &str) -> Nat {
        Nat::from_bigint(x.parse().unwrap())
    }
    pub fn decode(n: Nat) -> BigInt {
        n.into_bigint()
    }
}
#[cfg(profile = "u128")]
mod nums {
    pub fn nat(x: &str) -> u128 {
        x.parse().unwrap()
    }
    pub fn decode(n: u128) -> u128 {
        n
    }
}

#[cfg(not(runtime_only))]
fn generated(op: &str, a: &str, b: &str, c: &str) -> String {
    use isabelle_exported::ArithmeticPeano_Test::*;
    use nums::*;
    let (x, y, z) = (nat(a), nat(b), nat(c));
    match op {
        #[cfg(all(stage2, profile = "peano"))]
        "count" => scalar(decode(peano_count(&x))),
        #[cfg(not(all(stage2, profile = "peano")))]
        "count" => scalar(decode(peano_count(x))),
        "delta" => scalar(decode(peano_delta(x, y))),
        #[cfg(all(stage2, profile = "peano"))]
        "branch" => scalar(decode(peano_branch(&x, &y, z))),
        #[cfg(not(all(stage2, profile = "peano")))]
        "branch" => scalar(decode(peano_branch(x, y, z))),
        #[cfg(all(stage2, not(profile = "u128")))]
        "less" => truth(peano_compare(&x, &y)),
        #[cfg(not(all(stage2, not(profile = "u128"))))]
        "less" => truth(peano_compare(x, y)),
        _ => std::process::abort(),
    }
}

#[cfg(profile = "bigint")]
fn runtime(op: &str, a: &str, b: &str) -> String {
    use isabelle_exported::Rust_Source_BigInt::*;
    use num_bigint::BigInt;
    let av: BigInt = a.parse().unwrap();
    let bv: BigInt = b.parse().unwrap();
    let (x, y) = (
        Integer::from_bigint(av.clone()),
        Integer::from_bigint(bv.clone()),
    );
    let (m, n) = (Nat::from_bigint(av.clone()), Nat::from_bigint(bv.clone()));
    let (s, t) = (Int::from_bigint(av.clone()), Int::from_bigint(bv));
    let (sign, bytes) = av.to_bytes_be();
    match op {
        "add" => scalar((x + y).into_bigint()),
        "sub" => scalar((x - y).into_bigint()),
        "mul" => scalar((x * y).into_bigint()),
        "neg" => scalar((-x).into_bigint()),
        "intadd" => scalar((s + t).into_bigint()),
        "intsub" => scalar((s - t).into_bigint()),
        "intmul" => scalar((s * t).into_bigint()),
        "intneg" => scalar((-s).into_bigint()),
        "and" => scalar((x & y).into_bigint()),
        "or" => scalar((x | y).into_bigint()),
        "xor" => scalar((x ^ y).into_bigint()),
        "not" => scalar((!x).into_bigint()),
        "intand" => scalar((s & t).into_bigint()),
        "intor" => scalar((s | t).into_bigint()),
        "intxor" => scalar((s ^ t).into_bigint()),
        "intnot" => scalar((!s).into_bigint()),
        "nadd" => scalar((m + n).into_bigint()),
        "nsub" => scalar((m - n).into_bigint()),
        "nmul" => scalar((m * n).into_bigint()),
        "nat" => scalar(nat_of_integer(x).into_bigint()),
        "signed" => scalar(integer_of_nat(m).into_bigint()),
        "proj" => scalar(integer_of_int(s).into_bigint()),
        "double" => scalar(duplicate(x).into_bigint()),
        "abs" => scalar(abs_integer(x).into_bigint()),
        "mag" => {
            let (q, r) = divmod_abs(x, y);
            pair((q.into_bigint(), r.into_bigint()))
        }
        "lit" => scalar(Integer::from_bigint(BigInt::from_bytes_be(sign, &bytes)).into_bigint()),
        "litnat" => scalar(Nat::from_bigint(BigInt::from_bytes_be(sign, &bytes)).into_bigint()),
        _ => std::process::abort(),
    }
}

#[cfg(runtime_only)]
fn runtime(op: &str, a: &str, b: &str) -> String {
    use isabelle_exported::Rust_Numbers::*;
    let x = || a.parse::<i128>().unwrap();
    let y = || b.parse::<i128>().unwrap();
    let m = || a.parse::<u128>().unwrap();
    let n = || b.parse::<u128>().unwrap();
    match op {
        "add" => scalar(x().checked_add(y()).unwrap()),
        "sub" => scalar(x().checked_sub(y()).unwrap()),
        "mul" => scalar(x().checked_mul(y()).unwrap()),
        "neg" => scalar(x().checked_neg().unwrap()),
        "nadd" => scalar(m().checked_add(n()).unwrap()),
        "nsub" => scalar(m().saturating_sub(n())),
        "nmul" => scalar(m().checked_mul(n()).unwrap()),
        "low" => scalar(low(x())),
        "ulow" => scalar(unsigned_low(m())),
        "bits" => scalar(from_bits(m())),
        "amount" => scalar(amount(m())),
        "nat" => scalar(natural(x())),
        "signed" => scalar(signed(m())),
        "proj" => scalar(integer_of_int(Int(x()))),
        "double" => scalar(double(x())),
        "abs" => scalar(absolute(x())),
        "floor" => pair(floor(x(), y())),
        "mag" => pair(magnitudes(x(), y())),
        "unsigned" => pair(unsigned(m(), n())),
        _ => std::process::abort(),
    }
}

fn main() {
    std::panic::set_hook(Box::new(|info| {
        // Parsing or driver bugs must never be counted as library panics.
        let msg = info.to_string();
        if !msg.contains("Option::unwrap()") && !msg.contains("exceeds i128") {
            eprintln!("unexpected panic {msg}");
            std::process::abort();
        }
    }));
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let f: Vec<_> = line.split('\t').collect();
        let [id, op, a, b, c] = f.as_slice() else {
            std::process::abort()
        };
        let result = catch_unwind(AssertUnwindSafe(|| match *op {
            #[cfg(not(runtime_only))]
            "count" | "delta" | "branch" | "less" => generated(op, a, b, c),
            #[cfg(any(runtime_only, profile = "bigint"))]
            _ => runtime(op, a, b),
            #[cfg(all(not(runtime_only), not(profile = "bigint")))]
            _ => std::process::abort(),
        }));
        println!("{id}\t{}", result.unwrap_or_else(|_| "panic".to_string()));
    }
}
