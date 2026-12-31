// M. Sizes and alignments as the lengths of arrays

use std::mem::{self, MaybeUninit, align_of, size_of};

#[repr(C)]
#[derive(Clone, Copy)]
struct S {
    a: u8,
    b: u32,
}

const N: usize = size_of::<S>();
const M: usize = mem::align_of::<S>() * 2;

pub fn case_in_types() -> usize {
    let a: [u8; size_of::<S>()] = [0; size_of::<S>()];
    let b = [1u16; mem::align_of::<u64>() * 2 + 1];
    let c: [u8; mem::size_of::<u32>()] = 5u32.to_ne_bytes();
    a.len() * 1000 + b.len() * 10 + u32::from_ne_bytes(c) as usize
}

pub fn case_named() -> usize {
    let a: [u8; N] = [0; N];
    let b = [0; N * M];
    let _: &[u8] = &b;
    a.len() * 100 + b.len()
}

pub fn case_storage() -> u32 {
    #[repr(align(4))]
    struct Buffer([MaybeUninit<u8>; N * 3]);
    let mut buffer = Buffer([const { MaybeUninit::uninit() }; N * 3]);
    let p = buffer.0.as_mut_ptr() as *mut S;
    unsafe {
        for i in 0..3 {
            p.add(i).write(S { a: 1, b: i as u32 });
        }
        (*p.add(2)).b * 100 + (*p.add(1)).a as u32 * 10 + size_of::<Buffer>() as u32
    }
}

pub fn case_uninit_array() -> u32 {
    let mut b: MaybeUninit<[u32; size_of::<S>() / size_of::<u32>()]> = MaybeUninit::uninit();
    unsafe {
        (b.as_mut_ptr() as *mut S).write(S { a: 1, b: 2 });
        (*(b.as_ptr() as *const S)).b
    }
}

pub fn case_transmute() -> u32 {
    #[repr(C)]
    #[derive(Clone, Copy)]
    struct Two(u16, u16);
    union Both {
        two: Two,
        bytes: [u8; size_of::<Two>()],
    }
    let bytes: [u8; size_of::<Two>()] = unsafe { mem::transmute(Two(1, 2)) };
    let both = Both { two: Two(3, 4) };
    unsafe { bytes[2] as u32 * 10 + both.bytes[0] as u32 }
}

const A: usize = size_of::<u64>();
const B: usize = size_of::<[u16; 7]>();
const LARGER: usize = if A > B { A } else { B };

const fn round_up(n: usize, align: usize) -> usize {
    let mask = align - 1;
    (n + mask) & !mask
}

pub fn case_conditions_and_functions() -> usize {
    let a = [0u8; LARGER];
    let b: [u8; round_up(B, align_of::<u64>())] = [0; round_up(B, 8)];
    let c = [0u8; round_up(size_of::<u16>() + 3, 4) + 1];
    a.len() * 10000 + b.len() * 100 + c.len()
}

pub fn case_other_integers() -> usize {
    const SMALL: u8 = 200;
    const NEGATIVE: i32 = -3;
    let a = [0u8; SMALL as usize + 1];
    let b = [0u8; u8::MAX as usize + 1];
    let c = [0u8; u32::BITS as usize / 8];
    const FIVE: usize = (NEGATIVE + 8) as usize;
    (a.len() + b.len()) * 100 + c.len() * 10 + [(); FIVE].len()
}

pub fn case_precedence() -> usize {
    let a = [0u8; 1 + 2 * 3 - 4 / 2 % 3];
    let b = [0u8; (1 << 3 | 1) & !1];
    let c = [0u8; 2 as usize * 3];
    a.len() * 100 + b.len() * 10 + c.len()
}

static TABLE: [u8; N / 2] = [7; N / 2];
type Bytes = [u8; N];

pub fn case_statics_and_aliases() -> usize {
    let b: Bytes = [1; N];
    TABLE.len() * 100 + TABLE[3] as usize * 10 + b.len()
}

// The size of a type may need a length that is the size of another type.
struct Outer {
    x: [u16; size_of::<Middle>()],
}
struct Middle {
    y: [u32; size_of::<Inner>()],
    z: u8,
}
struct Inner(u8, u16);

pub fn case_sizes_in_sizes() -> usize {
    let o = Outer { x: [3; size_of::<Middle>()] };
    size_of::<Outer>() * 10 + o.x[size_of::<Inner>()] as usize
}

pub fn case_size_of_a_pointer_to_itself() -> usize {
    struct Node {
        next: *const Node,
        pad: [u8; size_of::<*const Node>()],
    }
    let n = Node { next: std::ptr::null(), pad: [1; 8] };
    size_of::<Node>() * 10 + n.pad.len() + n.next.is_null() as usize
}

struct Slots<T> {
    slots: [MaybeUninit<T>; M],
    used: usize,
}

impl<T> Slots<T> {
    fn new() -> Slots<T> {
        Slots { slots: [const { MaybeUninit::uninit() }; M], used: 0 }
    }
    fn push(&mut self, t: T) {
        self.slots[self.used].write(t);
        self.used += 1;
    }
    fn pop(&mut self) -> T {
        self.used -= 1;
        unsafe { self.slots[self.used].assume_init_read() }
    }
}

pub fn case_generic_type() -> u32 {
    let mut s = Slots::new();
    s.push(Box::new(1));
    s.push(Box::new(2));
    let a = *s.pop();
    a * 10 + *s.pop() + size_of::<Slots<u16>>() as u32 * 100
}

pub fn case_arguments() -> usize {
    struct Array<const K: usize>([u8; K]);
    fn sum<const K: usize>(a: [u8; K]) -> usize {
        K * a[0] as usize
    }
    let a: Array<{ size_of::<u32>() + 1 }> = Array([1, 2, 3, 4, 5]);
    sum::<{ size_of::<u16>() }>([3; 2]) * 100 + sum([2; size_of::<u64>()]) + a.0[4] as usize
}

struct Me {
    a: u32,
}

impl Me {
    fn bytes(&self) -> [u8; size_of::<Self>()] {
        self.a.to_le_bytes()
    }
}

pub fn case_self() -> usize {
    let b = Me { a: 0x0102 }.bytes();
    b.len() * 100 + b[0] as usize * 10 + b[1] as usize
}

pub fn case_items_in_a_block() -> usize {
    struct P(u8, u32);
    const K: usize = size_of::<P>();
    const T: [u8; K] = [1; K];
    struct Q([u8; K], [u8; T.len() * 2]);
    const fn twice(n: usize) -> usize {
        n * 2
    }
    size_of::<Q>() * 100 + [0u8; twice(K)].len()
}
