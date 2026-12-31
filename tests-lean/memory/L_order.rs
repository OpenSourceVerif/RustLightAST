// L. `<` and the like, `cmp`, and `derive` for them and for `Default`

use std::cmp::{max, min, Ordering};

pub fn case_library() -> bool {
    let a = [1, 2, 3];
    let v = vec![1, 2];
    let tuples = (1, 2) < (1, 3) && (2, 0) > (1, 9) && (1, "a", 'c') >= (1, "a", 'b') && () <= ();
    let slices = v[..] < a[..] && a > [1, 2, 2] && v < vec![2] && &a[..1] < &v[..];
    let strings = "a" < "b" && String::from("ab") > String::from("aa") && "" < "a";
    let options = None < Some(1) && Some(1) < Some(2) && Ok::<i32, i32>(5) < Err(1);
    tuples && slices && strings && options && Box::new(1) < Box::new(2)
}

pub fn case_cmp() -> i32 {
    let o = 1.cmp(&2);
    let n = match o {
        Ordering::Less => 1,
        Ordering::Equal => 2,
        Ordering::Greater => 3,
    };
    let later = o.reverse().then(Ordering::Less).is_gt() && Ordering::Equal.then_with(|| 3.cmp(&2)).is_ge();
    let partial = 'b'.partial_cmp(&'a') == Some(Ordering::Greater) && "abc".cmp("abd") == Ordering::Less;
    n + later as i32 * 10 + partial as i32 * 100 + (o as i8) as i32 + max(1, 2) * 1000 + min("b", "a").len() as i32
}

#[derive(PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Clone, Copy)]
struct Version {
    major: u32,
    minor: u32,
}

#[derive(PartialEq, PartialOrd)]
enum Shape {
    Empty,
    Pair(i32, i32),
    Named { x: u8 },
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
enum Level {
    Low = 1,
    Middle = 5,
    High,
}

pub fn case_derived() -> i32 {
    let l = [Shape::Empty, Shape::Pair(1, 2), Shape::Pair(1, 3), Shape::Pair(2, 0), Shape::Named { x: 1 }];
    let mut n = 0;
    for (i, a) in l.iter().enumerate() {
        for (j, b) in l.iter().enumerate() {
            if (a < b) == (i < j) && (a >= b) == (i >= j) {
                n += 1;
            }
        }
    }
    let v = Version { major: 1, minor: 2 };
    let versions = v < Version { major: 1, minor: 3 } && v.cmp(&Version { major: 0, minor: 9 }).is_gt();
    n + versions as i32 * 100 + (Level::Low < Level::Middle && Level::High > Level::Middle) as i32 * 1000
}

#[derive(PartialEq, Eq)]
struct Reversed(i32);

impl Ord for Reversed {
    fn cmp(&self, other: &Self) -> Ordering {
        other.0.cmp(&self.0)
    }
}

impl PartialOrd for Reversed {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

pub fn case_written() -> bool {
    Reversed(1) > Reversed(2)
        && [Reversed(1), Reversed(2)] < [Reversed(1), Reversed(1)]
        && max(Reversed(1), Reversed(2)) == Reversed(1)
        && Reversed(3).max(Reversed(2)) == Reversed(2)
}

pub fn case_sorted() -> bool {
    fn sort<T: PartialOrd>(v: &mut [T]) {
        for i in 0..v.len() {
            for j in 0..v.len() - 1 - i {
                if v[j] > v[j + 1] {
                    v.swap(j, j + 1);
                }
            }
        }
    }
    fn greater<T: Ord>(a: T, b: T) -> T {
        a.max(b)
    }
    let mut v = vec![3, 1, 2];
    sort(&mut v);
    let mut w = [(2, "b"), (1, "z"), (2, "a")];
    sort(&mut w);
    v == [1, 2, 3] && w == [(1, "z"), (2, "a"), (2, "b")] && greater(String::from("a"), String::from("b")) == "b"
}

#[derive(Default, PartialEq)]
struct Settings<T> {
    a: i32,
    b: Option<u8>,
    c: Vec<T>,
    d: bool,
    e: String,
}

#[derive(Default)]
struct Pair(u8, i64);

pub fn case_default() -> bool {
    let s: Settings<u8> = Settings::default();
    let p: Pair = Default::default();
    let changed = Settings { a: 4, ..Default::default() };
    s.a == 0 && s.b == None && s.c == [] && !s.d && s.e == "" && p.0 as i64 + p.1 == 0 && changed != s
}
