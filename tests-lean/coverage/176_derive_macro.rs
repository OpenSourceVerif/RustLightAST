// 176. Macros / Procedural Macro / Derive Macro: #[derive(Serialize)] (the standard derives: Traits / Derive)
// with: proc-macro support/176_macros.rs

use macros::Name;

trait Name {
    fn name() -> &'static str;
}

#[derive(Name)]
struct Point;

pub fn case_derive() -> bool {
    Point::name() == "Point"
}
