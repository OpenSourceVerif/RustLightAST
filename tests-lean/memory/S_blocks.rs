// Blocks of bytes by hand: a header with elements behind it, a packet, a table of functions, a block that grows, tags in the low bits.
use std::alloc::{alloc, dealloc, handle_alloc_error, realloc, Layout};
use std::cell::{Cell, UnsafeCell};
use std::mem::{align_of, size_of, transmute, ManuallyDrop, MaybeUninit};
use std::ptr::{self, addr_of, addr_of_mut, NonNull};

// header and elements in one block
#[repr(C)]
struct Header { len: usize, tag: u8 }
struct Thin<T> { p: NonNull<Header>, own: std::marker::PhantomData<T> }
impl<T: Copy> Thin<T> {
    fn layout(n: usize) -> (Layout, usize) {
        let (l, o) = Layout::new::<Header>().extend(Layout::array::<T>(n).unwrap()).unwrap();
        (l.pad_to_align(), o)
    }
    fn new(xs: &[T], tag: u8) -> Self {
        let (l, o) = Self::layout(xs.len());
        unsafe {
            let p: *mut u8 = alloc(l);
            if p.is_null() { handle_alloc_error(l); }
            (p as *mut Header).write(Header { len: xs.len(), tag });
            ptr::copy_nonoverlapping(xs.as_ptr(), p.add(o) as *mut T, xs.len());
            Thin { p: NonNull::new_unchecked(p as *mut Header), own: std::marker::PhantomData }
        }
    }
    fn slice(&self) -> &[T] {
        unsafe {
            let n: usize = (*self.p.as_ptr()).len;
            let (_, o) = Self::layout(n);
            std::slice::from_raw_parts((self.p.as_ptr() as *const u8).add(o) as *const T, n)
        }
    }
}
impl<T> Drop for Thin<T> {
    fn drop(&mut self) {
        unsafe {
            let n: usize = self.p.as_ref().len;
            let (l, _) = Layout::new::<Header>().extend(Layout::array::<T>(n).unwrap()).unwrap();
            dealloc(self.p.as_ptr() as *mut u8, l.pad_to_align());
        }
    }
}

pub fn case_thin() -> u64 {
    let a: Thin<u16> = Thin::new(&[1, 2, 3], 7);
    let b: Thin<u64> = Thin::new(&[10, 20], 8);
    let c: Thin<u128> = Thin::new(&[], 9);
    let t: u8 = unsafe { a.p.as_ref().tag + b.p.as_ref().tag + c.p.as_ref().tag };
    a.slice()[2] as u64 + b.slice()[1] + t as u64 * 100 + c.slice().len() as u64
}

// read numbers from a packet
#[repr(C, packed)]
#[derive(Clone, Copy)]
struct Packet { kind: u8, id: u32, len: u16 }
pub fn case_packet() -> u32 {
    let bytes: [u8; 9] = [0xff, 1, 2, 0, 0, 0, 5, 0, 0xee];
    let p: Packet = unsafe { ptr::read_unaligned(bytes.as_ptr().add(1) as *const Packet) };
    let id: u32 = p.id;
    let len: u16 = p.len;
    let q: *const u16 = addr_of!(p.len);
    id * 10 + len as u32 * 100 + p.kind as u32 + unsafe { q.read_unaligned() } as u32 + size_of::<Packet>() as u32
}

// sum type by hand with a function table
struct Table { call: unsafe fn(*const ()) -> u32, drop: unsafe fn(*mut ()) }
struct Any { p: *mut (), t: &'static Table }
unsafe fn call_box(p: *const ()) -> u32 { unsafe { **(p as *const Box<u32>) } }
unsafe fn drop_box(p: *mut ()) { unsafe { drop(Box::from_raw(p as *mut Box<u32>)); } }
unsafe fn call_num(p: *const ()) -> u32 { p.addr() as u32 }
unsafe fn drop_num(_: *mut ()) {}
static BOX: Table = Table { call: call_box, drop: drop_box };
static NUM: Table = Table { call: call_num, drop: drop_num };
impl Drop for Any { fn drop(&mut self) { unsafe { (self.t.drop)(self.p) } } }
pub fn case_table() -> u32 {
    let a: Any = Any { p: Box::into_raw(Box::new(Box::new(5u32))) as *mut (), t: &BOX };
    let b: Any = Any { p: ptr::without_provenance_mut(37), t: &NUM };
    let mut s: u32 = 0;
    for x in [&a, &b] { s = s * 100 + unsafe { (x.t.call)(x.p) }; }
    s
}

// growing a block of cells
pub fn case_grow() -> u32 {
    unsafe {
        let mut n: usize = 2;
        let mut p: *mut Cell<u32> = alloc(Layout::array::<Cell<u32>>(n).unwrap()) as *mut Cell<u32>;
        for i in 0..n { p.add(i).write(Cell::new(i as u32)); }
        for round in 0..3u32 {
            p = realloc(p as *mut u8, Layout::array::<Cell<u32>>(n).unwrap(), 2 * n * size_of::<u32>()) as *mut Cell<u32>;
            for i in n..2 * n { p.add(i).write(Cell::new((*p.add(i - n)).get() + round + 1)); }
            n *= 2;
        }
        let s: &[Cell<u32>] = std::slice::from_raw_parts(p, n);
        let mut t: u32 = 0;
        for c in s { t += c.replace(0); }
        dealloc(p as *mut u8, Layout::array::<Cell<u32>>(n).unwrap());
        t * 100 + n as u32
    }
}

// views of a number
pub fn case_views() -> u32 {
    let mut x: u64 = 0x0102030405060708;
    let p: *mut u64 = addr_of_mut!(x);
    unsafe {
        let b: &mut [u8; 8] = &mut *(p as *mut [u8; 8]);
        b.reverse();
        let w: [u32; 2] = transmute(x);
        let (pre, mid, post) = std::slice::from_raw_parts(p as *const u8, 8).align_to::<u16>();
        (w[0] >> 24) * 1000 + (w[1] & 0xff) + (pre.len() + mid.len() * 10 + post.len()) as u32 * 100
    }
}

// a stack of closures' results in uninitialised memory
pub fn case_guard() -> u32 {
    struct Fill<'a> { to: &'a mut [MaybeUninit<Box<u32>>; 4], n: usize }
    impl<'a> Drop for Fill<'a> {
        fn drop(&mut self) { for i in 0..self.n { unsafe { self.to[i].assume_init_drop(); } } }
    }
    let mut to: [MaybeUninit<Box<u32>>; 4] = [MaybeUninit::uninit(), MaybeUninit::uninit(), MaybeUninit::uninit(), MaybeUninit::uninit()];
    {
        let mut f: Fill = Fill { to: &mut to, n: 0 };
        for i in 0..3u32 { f.to[i as usize].write(Box::new(i)); f.n += 1; }
    }
    let mut f: ManuallyDrop<Fill> = ManuallyDrop::new(Fill { to: &mut to, n: 0 });
    for i in 0..4u32 { f.to[i as usize].write(Box::new(i + 1)); f.n += 1; }
    let xs: [Box<u32>; 4] = unsafe { ptr::read(f.to as *const _ as *const [Box<u32>; 4]) };
    *xs[0] * 1000 + *xs[1] * 100 + *xs[2] * 10 + *xs[3]
}

// lowest bits of a pointer, twice
pub fn case_low_bits() -> u32 {
    let x: u64 = 9;
    let p: *const u64 = &raw const x;
    let q: *const u64 = p.map_addr(|a| a | 3);
    let n: usize = q as usize;
    let back: *const u64 = (n & !(align_of::<u64>() - 1)) as *const u64;
    unsafe { (n & 7) as u32 * 100 + *back as u32 + *q.map_addr(|a| a & !7) as u32 }
}

