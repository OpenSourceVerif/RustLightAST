// 106. Borrowing & Lifetime / Lifetime / Lifetime Annotation: fn longest<'a>(a: &'a str, b: &'a str) -> &'a str
// part: arguments of a struct

struct Pair<'a, 'b> {
    a: &'a i32,
    b: &'b i32,
}

fn left<'a, 'b>(p: Pair<'a, 'b>) -> &'a i32 {
    if *p.b > 0 { p.a } else { p.a }
}

pub fn case_struct() -> i32 {
    let x = 3;
    let r = {
        let y = 8;
        left(Pair { a: &x, b: &y })
    };
    *r
}
