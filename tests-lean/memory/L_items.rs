// L. Items in the blocks of a function: types and implementations

use std::cell::Cell;

struct Pair {
    a: u8,
}

pub fn case_struct() -> u32 {
    // An item is visible in the whole block, also before it.
    let p = Point { x: 3, y: 4 };
    #[repr(C)]
    struct Point {
        x: u8,
        y: u32,
    }
    impl Point {
        fn sum(&self) -> u32 {
            self.x as u32 + self.y + offset()
        }
    }
    fn offset() -> u32 {
        100
    }
    p.sum() * 10 + std::mem::size_of::<Point>() as u32
}

pub fn case_tuple_struct() -> u32 {
    struct Meters(u32);
    struct Unit;
    let Meters(n) = Meters(7);
    match Unit {
        Unit => n,
    }
}

pub fn case_drop() -> u32 {
    struct Guard<'a>(&'a Cell<u32>, u32);
    impl<'a> Drop for Guard<'a> {
        fn drop(&mut self) {
            self.0.set(self.0.get() * 10 + self.1);
        }
    }
    let log = Cell::new(0);
    {
        let _a = Guard(&log, 1);
        let _b = Guard(&log, 2);
    }
    drop(Guard(&log, 3));
    log.get()
}

pub fn case_drop_of_a_raw_pointer() -> i32 {
    struct Owner {
        p: *mut i32,
    }
    impl Drop for Owner {
        fn drop(&mut self) {
            unsafe { drop(Box::from_raw(self.p)) }
        }
    }
    let o = Owner { p: Box::into_raw(Box::new(5)) };
    unsafe {
        *o.p += 1;
        *o.p
    }
}

pub fn case_clone() -> u32 {
    struct Counted(u32);
    impl Clone for Counted {
        fn clone(&self) -> Counted {
            Counted(self.0 + 1)
        }
    }
    let a = Counted(1);
    a.clone().clone().0
}

pub fn case_deref() -> u32 {
    use std::ops::{Deref, DerefMut};
    struct Holder(u32);
    impl Deref for Holder {
        type Target = u32;
        fn deref(&self) -> &u32 {
            &self.0
        }
    }
    impl DerefMut for Holder {
        fn deref_mut(&mut self) -> &mut u32 {
            &mut self.0
        }
    }
    let mut h = Holder(7);
    *h += 1;
    *h + h.count_ones()
}

pub fn case_union() -> u32 {
    #[repr(C)]
    union Word {
        n: u32,
        half: Half,
    }
    type Half = [u16; 2];
    let w = Word { half: [1, 2] };
    unsafe { w.n }
}

pub fn case_enum() -> i32 {
    #[repr(i8)]
    #[derive(Clone, Copy)]
    enum Sign {
        Minus = -1,
        Plus = 1,
    }
    enum Shape {
        Dot,
        Line(i32),
        Box { w: i32, h: i32 },
    }
    fn area(s: &Shape) -> i32 {
        match s {
            Shape::Dot => 0,
            Shape::Line(n) => *n,
            Shape::Box { w, h } => w * h,
        }
    }
    let total = area(&Shape::Dot) + area(&Shape::Line(5)) + area(&Shape::Box { w: 2, h: 3 });
    total * 10 + Sign::Minus as i32 + Sign::Plus as i32 * 2
}

pub fn case_generic() -> u32 {
    struct Wrap<T>(T);
    impl<T: Copy> Wrap<T> {
        fn get(&self) -> T {
            self.0
        }
    }
    Wrap(3u32).get() + Wrap(4u8).get() as u32
}

pub fn case_trait() -> u32 {
    trait Noise {
        fn volume(&self) -> u32;
        fn twice(&self) -> u32 {
            self.volume() * 2
        }
    }
    struct Dog(u32);
    impl Noise for Dog {
        fn volume(&self) -> u32 {
            self.0
        }
    }
    fn total<T: Noise>(x: &T, y: &dyn Fn(u32) -> u32) -> u32 {
        y(x.volume() + x.twice())
    }
    total(&Dog(4), &|n| n + 1)
}

pub fn case_implementation_for_an_outer_type() -> u32 {
    impl Pair {
        fn get(&self) -> u8 {
            self.a
        }
    }
    other_function()
}

fn other_function() -> u32 {
    Pair { a: 9 }.get() as u32
}

pub fn case_hidden_by_an_inner_block() -> usize {
    struct Pair {
        a: u32,
    }
    let here = std::mem::size_of::<Pair>();
    let inner = {
        struct Pair {
            a: u64,
        }
        std::mem::size_of::<Pair>()
    };
    let after = Pair { a: 1 };
    here * 100 + inner * 10 + after.a as usize
}

/// The type of the parameter is not the one that is declared in the body.
fn outer_parameter(p: Pair) -> usize {
    struct Pair {
        a: u32,
    }
    std::mem::size_of::<Pair>() * 10 + p.a as usize + Pair { a: 100 }.a as usize
}

pub fn case_parameter_with_the_outer_type() -> usize {
    outer_parameter(Pair { a: 1 })
}

pub fn case_in_a_closure_and_a_method() -> u32 {
    struct Outer(u32);
    impl Outer {
        fn run(&self) -> u32 {
            struct Inner(u32);
            impl Inner {
                fn take(self) -> u32 {
                    self.0 + base()
                }
            }
            Inner(self.0).take()
        }
    }
    fn base() -> u32 {
        20
    }
    let k = 3;
    let f = |x: u32| {
        struct Outer(u32);
        Outer(x).0 * k
    };
    f(4) + Outer(1).run()
}

pub fn case_recursive_type() -> u32 {
    struct Node {
        value: u32,
        next: Option<Box<Node>>,
    }
    fn sum(n: &Node) -> u32 {
        n.value + match &n.next {
            Some(m) => sum(m),
            None => 0,
        }
    }
    let last = Node { value: 2, next: None };
    sum(&Node { value: 1, next: Some(Box::new(last)) })
}
