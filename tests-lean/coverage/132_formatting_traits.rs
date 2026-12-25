// 132. Traits / Standard Trait / Formatting: Display, Debug

use std::fmt;

#[derive(Debug)]
struct P {
    x: i32,
}

impl fmt::Display for P {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "<{}>", self.x)
    }
}

pub fn case_display() -> bool {
    P { x: 5 }.to_string() == "<5>"
}

pub fn case_debug() -> bool {
    format!("{:?}", P { x: 5 }) == "P { x: 5 }"
}
