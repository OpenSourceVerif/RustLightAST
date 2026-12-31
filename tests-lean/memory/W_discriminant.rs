// W. Discriminants: the numbers of the variants of an enum

#[derive(Clone, Copy, PartialEq)]
enum Color {
    Red = 3,
    Green,
    Blue = -1,
    Black,
}

const BASE: isize = 4;
const SMALL: u8 = 4;

mod other {
    pub const N: isize = 100;
}

enum Computed {
    Shifted = 1 << 3,
    Named = BASE,
    Sum = BASE * 2 + 3,
    Not = !0,
    Or = 7 | 16,
    Letter = 'a' as isize,
    Byte = b'z' as isize,
    Block = { 90 },
    Path = other::N,
    Other = Color::Green as isize + 1,
    Next,
    Difference = 10 / 3 - 7 % 4 - 20,
}

#[repr(u8)]
#[derive(Clone, Copy)]
enum Flag {
    Read = 1 << 0,
    Write = 1 << 1,
    Execute = 1 << 2,
    Small = SMALL * 2,
    Limit = u8::MAX - 1,
    Last,
}

#[repr(i8)]
enum Signed {
    Low = -128,
    High = 127,
}

#[repr(u8)]
enum Mixed {
    Number(i32) = 7,
    Nothing = 9,
}

enum Plain {
    A,
    B,
    C,
}

struct Outer {
    color: Color,
}

pub fn case_written() -> i32 {
    Color::Red as i32 * 100 + Color::Green as i32
}

pub fn case_negative() -> i32 {
    Color::Blue as i32 * 100 + Color::Black as i32
}

pub fn case_negative_unsigned() -> u8 {
    Color::Blue as u8
}

pub fn case_plain() -> usize {
    Plain::A as usize * 100 + Plain::B as usize * 10 + Plain::C as usize
}

pub fn case_operators() -> i64 {
    Computed::Shifted as i64 * 10000 + Computed::Sum as i64 * 100 + Computed::Or as i64
}

pub fn case_constants() -> i64 {
    Computed::Named as i64 + Computed::Path as i64
}

pub fn case_not() -> i64 {
    Computed::Not as i64
}

pub fn case_characters() -> i64 {
    Computed::Letter as i64 * 1000 + Computed::Byte as i64
}

pub fn case_block() -> i64 {
    Computed::Block as i64
}

pub fn case_of_other_enum() -> i64 {
    Computed::Other as i64 * 10 + Computed::Next as i64
}

pub fn case_difference() -> i64 {
    Computed::Difference as i64
}

pub fn case_flags() -> u8 {
    Flag::Read as u8 | Flag::Write as u8 | Flag::Execute as u8 | Flag::Small as u8
}

pub fn case_flag_limit() -> i32 {
    Flag::Limit as i32 * 1000 + Flag::Last as i32
}

pub fn case_flag_as_signed() -> i8 {
    Flag::Last as i8
}

pub fn case_signed() -> i32 {
    Signed::Low as i32 * 1000 + Signed::High as i32
}

pub fn case_signed_extends() -> u32 {
    Signed::Low as u32
}

pub fn case_match() -> i32 {
    let ms = [Mixed::Number(5), Mixed::Nothing];
    let mut sum = 0;
    for m in &ms {
        sum = sum * 10 + match m {
            Mixed::Number(n) => *n,
            Mixed::Nothing => 1,
        };
    }
    sum
}

pub fn case_of_place() -> i32 {
    let o = Outer { color: Color::Green };
    let r = &o;
    r.color as i32 + o.color as i32
}

fn number(c: Color) -> i32 {
    match c {
        Color::Red => 1,
        Color::Green => 2,
        c => c as i32,
    }
}

pub fn case_as_flag_set() -> i32 {
    number(Color::Red) * 100 + number(Color::Green) * 10 + number(Color::Blue)
}

const LAST: i32 = Color::Green as i32 + 1;

pub fn case_in_constant() -> i32 {
    LAST
}
