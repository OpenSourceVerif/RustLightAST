// 012. Types / Compound / Enum: enum E { A, B(i32), C { x: i32 } }

enum E {
    A,
    B(i32),
    C { x: i32, y: i32 },
}

fn value(e: E) -> i32 {
    match e {
        E::A => 0,
        E::B(n) => n,
        E::C { y, x } => x - y,
    }
}

pub fn case_variants() -> i32 {
    value(E::A) + value(E::B(5)) * 10 + value(E::C { x: 9, y: 2 }) * 100
}

enum List {
    Nil,
    Cons(u8, Box<List>),
}

fn length(l: List) -> u8 {
    match l {
        List::Nil => 0,
        List::Cons(_, rest) => 1 + length(*rest),
    }
}

pub fn case_recursive() -> u8 {
    length(List::Cons(1, Box::new(List::Cons(2, Box::new(List::Nil)))))
}
