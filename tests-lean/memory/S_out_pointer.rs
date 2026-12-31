// S. a struct that is written field by field through a pointer

use std::mem::MaybeUninit;
use std::ptr::addr_of_mut;

struct Config {
    name: String,
    sizes: [u32; 2],
    parent: Option<Box<Config>>,
    flag: bool,
}

// Writes every field, and says whether it did.
unsafe fn init(out: *mut Config, n: u32) -> bool {
    if n == 0 {
        return false;
    }
    unsafe {
        addr_of_mut!((*out).name).write(String::from("config"));
        addr_of_mut!((*out).sizes[0]).write(n);
        addr_of_mut!((*out).sizes[1]).write(n + 1);
        addr_of_mut!((*out).parent).write(None);
        addr_of_mut!((*out).flag).write(true);
    }
    true
}

pub fn case_out_pointer() -> u32 {
    let mut m: MaybeUninit<Config> = MaybeUninit::uninit();
    let c: Config = unsafe {
        if !init(m.as_mut_ptr(), 0) && init(m.as_mut_ptr(), 5) {
            m.assume_init()
        } else {
            return 0;
        }
    };
    c.sizes[0] * 100 + c.sizes[1] * 10 + c.name.len() as u32 + (c.flag && c.parent.is_none()) as u32
}

struct Pair<A, B> {
    a: A,
    b: B,
}

unsafe fn fill<A, B>(out: *mut Pair<A, B>, a: A, b: B) {
    unsafe {
        let p: *mut A = &raw mut (*out).a;
        let q: *mut B = addr_of_mut!((*out).b);
        q.write(b);
        p.write(a);
    }
}

pub fn case_generic() -> i32 {
    let mut m: MaybeUninit<Pair<Box<i32>, u8>> = MaybeUninit::uninit();
    let p: Pair<Box<i32>, u8> = unsafe {
        fill(m.as_mut_ptr(), Box::new(5), 6);
        m.assume_init()
    };
    *p.a * 10 + p.b as i32
}

// The memory of the box is there before its value.
pub fn case_in_a_new_box() -> i32 {
    unsafe {
        let p: *mut MaybeUninit<Pair<i32, Vec<i32>>> =
            Box::into_raw(Box::new(MaybeUninit::uninit()));
        fill(p as *mut Pair<i32, Vec<i32>>, 1, vec![2, 3]);
        let b: Box<Pair<i32, Vec<i32>>> = Box::from_raw(p as *mut Pair<i32, Vec<i32>>);
        b.a * 100 + b.b[0] * 10 + b.b[1]
    }
}
