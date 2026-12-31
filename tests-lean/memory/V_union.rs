// V. Unions: a value of one field, read back by the same field

use std::mem::ManuallyDrop;

#[derive(Clone, Copy)]
struct Pair {
    x: i32,
    y: i32,
}

#[derive(Clone, Copy)]
union Word {
    n: u32,
    m: i32,
    pair: Pair,
    halves: [u16; 2],
}

impl Word {
    const fn new(n: u32) -> Word {
        Word { n }
    }

    fn get(&self) -> u32 {
        unsafe { self.n }
    }

    fn set(&mut self, n: u32) {
        self.n = n;
    }
}

union Slot<T> {
    value: ManuallyDrop<T>,
    empty: (),
}

impl<T> Slot<T> {
    fn new(value: T) -> Slot<T> {
        Slot { value: ManuallyDrop::new(value) }
    }

    unsafe fn take(self) -> T {
        unsafe { ManuallyDrop::into_inner(self.value) }
    }
}

#[derive(Clone, Copy)]
union Either<A: Copy, B: Copy> {
    left: A,
    right: B,
}

union Borrowed<'a> {
    one: &'a i32,
    many: &'a [i32],
}

struct Tagged {
    is_pair: bool,
    word: Word,
}

const FIVE: Word = Word::new(5);
static SIX: Word = Word { n: 6 };

pub fn case_read() -> u32 {
    let w = Word { n: 7 };
    unsafe { w.n }
}

pub fn case_read_part() -> i32 {
    let w = Word { pair: Pair { x: 1, y: 2 } };
    unsafe { w.pair.x * 10 + w.pair.y }
}

pub fn case_methods() -> u32 {
    let mut w = Word::new(3);
    w.set(w.get() + 1);
    w.get()
}

pub fn case_assign_same_field() -> u32 {
    let mut w = Word { n: 1 };
    w.n = 2;
    unsafe {
        w.n += 5;
        w.n
    }
}

pub fn case_assign_part() -> i32 {
    let mut w = Word { pair: Pair { x: 1, y: 2 } };
    w.pair.x = 5;
    unsafe { w.pair.x + w.pair.y }
}

pub fn case_borrow_parts() -> i32 {
    let mut w = Word { pair: Pair { x: 1, y: 2 } };
    unsafe {
        let x = &mut w.pair.x;
        let y = &mut w.pair.y;
        std::mem::swap(x, y);
        w.pair.x * 10 + w.pair.y
    }
}

pub fn case_borrow_element() -> u16 {
    let mut w = Word { halves: [1, 2] };
    unsafe {
        let h = &mut w.halves;
        h[1] = 5;
        w.halves[0] + w.halves[1]
    }
}

pub fn case_raw_without_unsafe() -> u32 {
    let mut w = Word { n: 1 };
    let p = &raw mut w.n;
    unsafe {
        *p = 9;
        w.n
    }
}

pub fn case_raw_through_reference() -> u32 {
    let mut w = Word { n: 1 };
    let r = &mut w;
    let p = &raw mut r.n;
    unsafe {
        *p += 1;
        *p
    }
}

pub fn case_copies() -> u32 {
    let w = Word { n: 1 };
    let mut v = w;
    v.n = 2;
    let u = v.clone();
    unsafe { w.n * 100 + v.n * 10 + u.n }
}

pub fn case_constant_and_static() -> u32 {
    let mut w = FIVE;
    unsafe { w.n += 10 };
    w.get() + SIX.get()
}

pub fn case_pattern() -> i32 {
    let w = Word { pair: Pair { x: 1, y: 2 } };
    unsafe {
        let Word { pair: Pair { x, y } } = w;
        x * 10 + y
    }
}

pub fn case_match() -> u32 {
    let w = Word { n: 11 };
    unsafe {
        match w {
            Word { n: 10 } => 1,
            Word { n: k @ 11..=20 } => k * 2,
            Word { n } => n,
        }
    }
}

pub fn case_pattern_by_reference() -> u32 {
    let mut w = Word { n: 1 };
    unsafe {
        let Word { n } = &mut w;
        *n += 4;
        w.n
    }
}

pub fn case_pattern_wild() -> u32 {
    let w = Word { n: 1 };
    let Word { n: _ } = w;
    w.get()
}

pub fn case_generic() -> i32 {
    let s = Slot::new(Box::new(5));
    unsafe { *s.take() }
}

pub fn case_generic_copy() -> i32 {
    let e: Either<i32, bool> = Either { left: 4 };
    let f = e;
    unsafe { e.left + f.left }
}

pub fn case_generic_right() -> bool {
    let e = Either::<i32, bool> { right: true };
    unsafe { e.right }
}

pub fn case_lifetime() -> i32 {
    let n = 5;
    let b = Borrowed { one: &n };
    unsafe { *b.one }
}

pub fn case_in_struct() -> i32 {
    let t = Tagged { is_pair: true, word: Word { pair: Pair { x: 3, y: 4 } } };
    if t.is_pair { unsafe { t.word.pair.y } } else { t.word.get() as i32 }
}

pub fn case_boxed() -> u32 {
    let mut b = Box::new(Word { n: 1 });
    b.n = 8;
    b.get()
}

pub fn case_array_of_unions() -> u32 {
    let mut words = [Word { n: 1 }; 3];
    words[1].n = 5;
    unsafe { words[0].n + words[1].n + words[2].n }
}

pub fn case_closure() -> u32 {
    let mut w = Word { n: 1 };
    let mut add = |k: u32| unsafe { w.n += k };
    add(2);
    add(3);
    w.get()
}

pub fn case_no_drop() -> i32 {
    let mut n = 1;
    struct_with_drop(&mut n);
    n
}

struct Count<'a>(&'a mut i32);

impl Drop for Count<'_> {
    fn drop(&mut self) {
        *self.0 += 1;
    }
}

fn struct_with_drop(n: &mut i32) {
    let _slot = Slot::new(Count(n));
}

union Closing {
    n: *mut i32,
}

impl Drop for Closing {
    fn drop(&mut self) {
        unsafe { *self.n += 10 }
    }
}

pub fn case_written_drop() -> i32 {
    let mut n = 1;
    {
        let _c = Closing { n: &raw mut n };
    }
    n
}

fn union(union: i32) -> i32 {
    union + 1
}

pub fn case_name_union() -> i32 {
    let union = union(1);
    union
}
