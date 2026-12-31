// L. `==` and `!=` for values that are no numbers

use std::cell::{Cell, RefCell};
use std::rc::Rc;

pub fn case_tuples() -> bool {
    let a = (1, true, 'c');
    a == (1, true, 'c') && a != (2, true, 'c') && ((1,), 2) == ((1,), 2) && () == ()
}

pub fn case_sequences() -> bool {
    let a = [1u8, 2, 3];
    let v = vec![2u8, 3];
    let arrays = a == [1, 2, 3] && [[1, 2], [3, 4]] != [[1, 2], [3, 5]] && [0i32; 0] == [];
    let slices = a[1..] == v[..] && &a[1..] == [2, 3] && a[..2] == [1, 2] && &a[..] != &v[..];
    let vecs = v == [2, 3] && v == vec![2, 3] && v == &[2, 3] && v == &a[1..] && a[1..] == v && v != Vec::new();
    arrays && slices && vecs
}

pub fn case_strings() -> bool {
    let s = String::from("ab");
    let t = "ab";
    let v = vec!["a", "b"];
    s == "ab" && t == s && *t == s && s == *t && s == s.clone() && "abc" != t && v == ["a", "b"] && vec![s] == [t]
}

pub fn case_library() -> bool {
    let x = Some(1);
    let r: Result<i32, String> = Err("x".to_string());
    let options = x == Some(1) && x != None && x.as_ref() == Some(&1) && Some("a") == Some("a");
    let boxes = Box::new(1) == Box::new(1) && Rc::new(vec![1]) == Rc::new(vec![1]);
    let cells = Cell::new(1) == Cell::new(1) && RefCell::new(2) != RefCell::new(3);
    options && boxes && cells && r != Ok(1) && r == Err(String::from("x")) && (1..3) == (1..3)
}

#[derive(PartialEq, Clone)]
struct Tree {
    v: i32,
    names: Vec<u8>,
    below: Option<Box<Tree>>,
}

#[derive(PartialEq, Eq, Debug, Clone, Copy)]
enum Shape<T> {
    Empty,
    Pair(T, u8),
    Named { x: T },
}

#[repr(packed)]
#[derive(PartialEq, Clone, Copy)]
struct Packed {
    a: u8,
    b: u32,
}

pub fn case_derived_struct() -> bool {
    let leaf = Tree { v: 1, names: vec![2], below: None };
    let t = Tree { v: 1, names: vec![2], below: Some(Box::new(leaf.clone())) };
    let p = Packed { a: 1, b: 2 };
    leaf == leaf.clone() && leaf != t && t == t.clone() && p == p && p != Packed { a: 1, b: 3 }
}

pub fn case_derived_enum() -> i32 {
    let l = [Shape::Empty, Shape::Pair(1, 2), Shape::Pair(1, 3), Shape::Named { x: 1 }, Shape::Named { x: 2 }];
    let mut n = 0;
    for (i, a) in l.iter().enumerate() {
        for (j, b) in l.iter().enumerate() {
            if (a == b) == (i == j) {
                n += 1;
            }
        }
    }
    assert_eq!(l[0], Shape::Empty);
    n
}

struct Loud<'a>(&'a Cell<i32>, i32);

impl<'a> PartialEq for Loud<'a> {
    fn eq(&self, other: &Self) -> bool {
        self.0.set(self.0.get() * 10 + self.1);
        self.1 == other.1
    }
}

pub fn case_written() -> i32 {
    let k = Cell::new(0);
    let a = [Loud(&k, 1), Loud(&k, 2), Loud(&k, 3)];
    let b = [Loud(&k, 1), Loud(&k, 5), Loud(&k, 3)];
    let arrays = a == b;
    let tuples = (Loud(&k, 1), Loud(&k, 2)) == (Loud(&k, 2), Loud(&k, 2));
    let lengths = a[..2] == b[..];
    let same = Some(Loud(&k, 4)) != Some(Loud(&k, 4));
    k.get() + (arrays || tuples || lengths || same) as i32
}

struct Odd(i32);

impl PartialEq for Odd {
    fn eq(&self, _other: &Odd) -> bool {
        true
    }
    fn ne(&self, _other: &Odd) -> bool {
        true
    }
}

pub fn case_written_ne() -> i32 {
    let (a, b) = (Odd(1), Odd(2));
    let direct = a == b && a != b;
    let tuples = (Odd(1), 1) != (Odd(1), 1);
    let options = Some(Odd(a.0)) != Some(Odd(b.0));
    direct as i32 + tuples as i32 * 10 + options as i32 * 100
}

pub fn case_bounds() -> bool {
    fn position<T: PartialEq + Copy>(v: &[T], x: T) -> Option<usize> {
        for (i, y) in v.iter().enumerate() {
            if *y == x {
                return Some(i);
            }
        }
        None
    }
    fn same<T: Eq>(a: &T, b: &T) -> bool {
        a == b
    }
    position(&[1, 2], 2) == Some(1)
        && position(&["a"], "b") == None
        && position(&[(1, Some('c'))], (1, Some('c'))) == Some(0)
        && same(&vec![Shape::Pair("x", 1)], &vec![Shape::Pair("x", 1)])
}

pub fn case_methods() -> bool {
    1.eq(&1) && vec![1].eq(&vec![1]) && "a".eq("a") && Some(1).ne(&None) && PartialEq::eq(&Odd(1), &Odd(2))
}

pub fn case_not_moved() -> usize {
    let a = String::from("x");
    let b = String::from("x");
    let v = vec![a.clone()];
    if a == b && v == [b.as_str()] { a.len() + b.len() + v.len() } else { 0 }
}

pub fn case_first_difference_decides() -> bool {
    let mut a = std::mem::MaybeUninit::<(u32, u32)>::uninit();
    unsafe {
        (&raw mut (*a.as_mut_ptr()).0).write(1);
        *a.as_ptr() == (2, 2)
    }
}
