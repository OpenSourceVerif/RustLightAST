// `const N: usize` as a parameter of structs, implementations, traits and functions: found
// from an array, written, or taken from the type that is wanted.

use std::mem::MaybeUninit;

#[derive(Clone, Copy)]
struct Buffer<T, const N: usize> {
    data: [T; N],
    len: usize,
}

impl<T: Copy, const N: usize> Buffer<T, N> {
    fn new(x: T) -> Self {
        Buffer { data: [x; N], len: 0 }
    }

    fn from(data: [T; N]) -> Buffer<T, N> {
        Buffer { data, len: N }
    }

    fn push(&mut self, x: T) -> bool {
        if self.len == N {
            return false;
        }
        self.data[self.len] = x;
        self.len += 1;
        true
    }

    fn capacity(&self) -> usize {
        N
    }

    fn array(&self) -> &[T; N] {
        &self.data
    }

    fn slice(&self) -> &[T] {
        &self.data[..self.len]
    }
}

impl Buffer<u8, 4> {
    fn word(&self) -> u32 {
        let mut n = 0;
        for x in self.data.iter() {
            n = n * 256 + *x as u32;
        }
        n
    }
}

fn sum<const N: usize>(xs: [i32; N]) -> i32 {
    let mut n = 0;
    for i in 0..N {
        n += xs[i];
    }
    n
}

fn length<T, const N: usize>(_: &[T; N]) -> usize {
    N
}

const SIZE: usize = 4;

pub fn case_buffer() -> i32 {
    let mut b: Buffer<i32, 3> = Buffer::new(0);
    let all = b.push(4) && b.push(5) && b.push(6);
    let more = b.push(7);
    b.data[0] + b.data[1] * 10 + b.data[2] * 100 + all as i32 * 1000 + more as i32 * 10000
}

pub fn case_from_array() -> i32 {
    let b = Buffer::from([1, 2, 3, 4]);
    sum(b.data) * 100 + sum([4; 2]) * 10 + b.capacity() as i32
}

pub fn case_written() -> usize {
    let a = Buffer::<u8, 7>::new(1);
    let b: Buffer<u8, SIZE> = Buffer::new(1);
    let c: Buffer<u8, { 2 }> = Buffer::new(1);
    a.array().len() * 100 + b.capacity() * 10 + length::<_, 2>(c.array())
}

pub fn case_certain_number() -> u32 {
    Buffer::from([0, 1, 2, 3]).word()
}

pub fn case_slice_and_copy() -> i32 {
    let mut b: Buffer<i32, 8> = Buffer::new(0);
    b.push(1);
    let c = b;
    b.push(2);
    let mut n = 0;
    for x in b.slice() {
        n = n * 10 + x;
    }
    n * 10 + c.clone().slice().len() as i32
}

struct Tag<const N: usize>;

trait Length {
    fn length(&self) -> usize;
    fn plus<const M: usize>(&self) -> usize {
        self.length() + M
    }
}

impl<const N: usize> Length for Tag<N> {
    fn length(&self) -> usize {
        N
    }
}

impl<T, const N: usize> Length for [T; N] {
    fn length(&self) -> usize {
        N * 2
    }
}

pub fn case_traits() -> usize {
    let t: Tag<21> = Tag;
    t.length() * 1000 + [1, 2, 3].length() * 100 + Tag::<5>.plus::<6>()
}

struct Matrix<const R: usize, const C: usize> {
    rows: [[i32; C]; R],
}

impl<const R: usize, const C: usize> Matrix<R, C> {
    fn transposed(&self) -> Matrix<C, R> {
        let mut rows = [[0; R]; C];
        for i in 0..R {
            for j in 0..C {
                rows[j][i] = self.rows[i][j];
            }
        }
        Matrix { rows }
    }
}

pub fn case_two_numbers() -> i32 {
    let m = Matrix { rows: [[1, 2, 3], [4, 5, 6]] };
    let t = m.transposed();
    t.rows[2][0] * 100 + t.rows[0][1] * 10 + t.rows.len() as i32
}

struct Slots<T, const N: usize> {
    slots: [MaybeUninit<T>; N],
    used: usize,
}

impl<T, const N: usize> Slots<T, N> {
    fn new() -> Self {
        let slots = unsafe { MaybeUninit::<[MaybeUninit<T>; N]>::uninit().assume_init() };
        Slots { slots, used: 0 }
    }

    fn push(&mut self, x: T) {
        assert!(self.used < N);
        self.slots[self.used].write(x);
        self.used += 1;
    }

    fn pop(&mut self) -> Option<T> {
        if self.used == 0 {
            return None;
        }
        self.used -= 1;
        Some(unsafe { self.slots[self.used].as_ptr().read() })
    }
}

impl<T, const N: usize> Drop for Slots<T, N> {
    fn drop(&mut self) {
        while let Some(x) = self.pop() {
            drop(x);
        }
    }
}

pub fn case_slots() -> i32 {
    let mut s: Slots<Box<i32>, 4> = Slots::new();
    s.push(Box::new(3));
    s.push(Box::new(5));
    s.push(Box::new(7));
    let x = s.pop().unwrap();
    let y = s.pop().unwrap();
    *x * 10 + *y
}

pub fn case_too_many() -> i32 {
    let mut s: Slots<i32, 1> = Slots::new();
    s.push(1);
    s.push(2);
    0
}

pub fn case_pointers() -> i32 {
    fn at<T, const N: usize>(p: *mut [T; N], i: usize) -> *mut T {
        assert!(i < N);
        unsafe { (p as *mut T).add(i) }
    }
    let f: fn([i32; 2]) -> i32 = sum;
    let mut a = [1, 2, 3];
    let p = &raw mut a;
    unsafe {
        *at(p, 2) = 9;
        *at(p, 0) * 10 + *at(p, 2) + f([100, 100])
    }
}
