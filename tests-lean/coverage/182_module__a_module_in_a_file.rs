// 182. Module & Global / Module / Module Definition: mod geometry { pub fn area() {} }, mod utils; (a file module)
// part: a module in a file
// with: module support/182_utils.rs

mod utils;

pub fn case_file() -> i32 {
    utils::answer()
}
