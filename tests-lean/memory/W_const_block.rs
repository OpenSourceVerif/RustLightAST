// W. const { .. }, and constants as the elements of an array

use std::mem::MaybeUninit;

const NONE: Option<Box<i32>> = None;
const N: usize = 3;

pub fn case_constant() -> i32 {
    let mut a = [NONE; N];
    a[1] = Some(Box::new(4));
    let mut n = 0;
    for x in &a {
        n += match x {
            Some(b) => **b,
            None => 1,
        };
    }
    n
}

pub fn case_vectors() -> usize {
    let mut a = [const { Vec::<i32>::new() }; 4];
    a[0].push(1);
    a[1].push(2);
    a[1].push(3);
    a[0].len() * 10 + a[1].len() + a[2].len()
}

pub fn case_block() -> i32 {
    let x = const { 1 + 2 };
    x * 2
}

pub fn case_uninit() -> i32 {
    let mut a: [MaybeUninit<Box<i32>>; N] = [const { MaybeUninit::uninit() }; N];
    for i in 0..N {
        a[i].write(Box::new(i as i32));
    }
    let mut n = 0;
    for x in a {
        n += *unsafe { x.assume_init() };
    }
    n
}
