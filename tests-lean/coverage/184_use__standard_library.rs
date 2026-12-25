// 184. Module & Global / Module / Use Declaration: use std::collections::HashMap;, use a::{b, c};, pub use x::y;
// part: standard library

use std::collections::HashMap;

pub fn case_std() -> usize {
    let m: HashMap<i32, i32> = HashMap::new();
    m.len()
}
