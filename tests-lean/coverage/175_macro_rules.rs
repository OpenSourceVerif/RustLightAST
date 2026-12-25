// 175. Macros / Declarative Macro / macro_rules!: macro_rules! sq { ($x:expr) => { $x * $x }; }

macro_rules! sq {
    ($x:expr) => {
        $x * $x
    };
}

macro_rules! sum { () => { 0 }; ($x:expr $(, $y:expr)*) => { $x + sum!($($y),*) }; }

pub fn case_expression() -> i32 {
    sq!(3 + 1)
}

pub fn case_repetition() -> i32 {
    sum!(1, 2, 3)
}
