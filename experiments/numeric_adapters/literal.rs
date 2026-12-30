// Compiled beside an unchanged copy of the Stage 2 module.
mod HolP1;
use HolP1::Literal;
use std::io::{self, BufRead};

fn main() {
    for line in io::stdin().lock().lines() {
        let xs: Vec<u8> = line
            .unwrap()
            .split_whitespace()
            .map(|x| x.parse().unwrap())
            .collect();
        let mut v = HolP1::i2r_literal(&xs);
        let mut ys = Vec::new();
        while let Literal::Literal(a, b, c, d, e, f, g, tail) = v {
            let byte = [a, b, c, d, e, f, g]
                .into_iter()
                .rev()
                .fold(0u8, |z, bit| z * 2 + u8::from(bit));
            ys.push(byte.to_string());
            v = *tail;
        }
        println!("{}", ys.join(" "));
    }
}
