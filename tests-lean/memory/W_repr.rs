// W. `repr`: what a program does does not depend on it, but for fields that are not
// aligned

use std::marker::PhantomData;

#[repr(C)]
#[derive(Clone, Copy)]
struct Point {
    x: u8,
    y: u32,
}

#[repr(C, packed)]
#[derive(Clone, Copy)]
struct Header {
    kind: u8,
    length: u32,
    bytes: [u8; 3],
    pair: (u16, u8),
}

#[repr(packed(2))]
struct Wide {
    port: u16,
    length: u64,
    header: Header,
}

#[repr(C, align(64))]
struct Line {
    n: u32,
}

#[repr(align(2), align(8))]
enum Aligned {
    Some(u8),
    None,
}

#[repr(transparent)]
struct Id<T> {
    n: u32,
    of: PhantomData<T>,
}

#[repr(C, u8)]
enum Message {
    Number(i32),
    Pair { a: u8, b: u16 },
    Nothing,
}

#[repr(Rust)]
struct Usual {
    n: i32,
}

#[repr(packed)]
struct Owner {
    kind: u8,
    text: Box<i32>,
    other: Box<i32>,
}

pub fn case_c() -> u32 {
    let mut p = Point { x: 1, y: 2 };
    let r = &mut p.y;
    *r += 1;
    p.x as u32 + p.y
}

pub fn case_packed_values() -> u32 {
    let mut h = Header { kind: 1, length: 2, bytes: [3, 4, 5], pair: (6, 7) };
    h.length += 10;
    h.pair.0 = 8;
    let copy = h.length;
    copy + h.kind as u32 + h.pair.0 as u32
}

pub fn case_packed_bytes() -> u8 {
    let h = Header { kind: 1, length: 2, bytes: [3, 4, 5], pair: (6, 7) };
    let k = &h.kind;
    let b = &h.bytes;
    let last = &h.pair.1;
    let one = &h.bytes[1];
    *k + b[0] + *last + *one
}

pub fn case_packed_by_two() -> u16 {
    let mut w = Wide { port: 1, length: 2, header: Header { kind: 1, length: 2, bytes: [3, 4, 5], pair: (6, 7) } };
    let p = &mut w.port;
    *p = 5;
    let h = &w.header;
    *(&w.port) + h.kind as u16
}

pub fn case_packed_raw() -> u32 {
    let mut h = Header { kind: 1, length: 2, bytes: [3, 4, 5], pair: (6, 7) };
    let p = &raw mut h.length;
    let q = &raw mut h.bytes[1];
    unsafe { *q = 9 };
    if p.is_null() { 0 } else { h.bytes[1] as u32 }
}

pub fn case_packed_pattern() -> u32 {
    let h = Header { kind: 1, length: 2, bytes: [3, 4, 5], pair: (6, 7) };
    let Header { kind, length, .. } = h;
    let Header { kind: k, .. } = &h;
    match h.length {
        2 => kind as u32 + length + *k as u32,
        _ => 0,
    }
}

pub fn case_packed_closure() -> u32 {
    let mut h = Header { kind: 1, length: 2, bytes: [3, 4, 5], pair: (6, 7) };
    let mut f = |n: u32| h.length += n;
    f(1);
    f(2);
    h.length
}

pub fn case_packed_owner() -> i32 {
    let mut o = Owner { kind: 1, text: Box::new(2), other: Box::new(3) };
    o.other = Box::new(4);
    let f = || *o.text;
    let r = f();
    let inside = &*o.other;
    r * 10 + *inside
}

pub fn case_packed_move_out() -> i32 {
    let o = Owner { kind: 1, text: Box::new(2), other: Box::new(3) };
    let f = || o.text;
    let other = o.other;
    *f() * 10 + *other
}

pub fn case_align() -> u32 {
    let mut lines = [Line { n: 1 }, Line { n: 2 }];
    let r = &mut lines[1].n;
    *r = 5;
    lines[0].n + lines[1].n
}

pub fn case_align_enum() -> u8 {
    let a = Aligned::Some(3);
    let b = Aligned::None;
    let of = |a: &Aligned| match a {
        Aligned::Some(n) => *n,
        Aligned::None => 1,
    };
    of(&a) * 10 + of(&b)
}

pub fn case_transparent() -> u32 {
    let id: Id<String> = Id { n: 4, of: PhantomData };
    id.n
}

pub fn case_c_enum() -> i32 {
    let ms = [Message::Number(5), Message::Pair { a: 1, b: 2 }, Message::Nothing];
    let mut sum = 0;
    for m in &ms {
        sum += match m {
            Message::Number(n) => *n,
            Message::Pair { a, b } => *a as i32 + *b as i32,
            Message::Nothing => 100,
        };
    }
    sum
}

pub fn case_rust() -> i32 {
    Usual { n: 1 }.n
}
