// L. The methods of iterators over slices, vectors and ranges

use std::cell::RefCell;
use std::mem::MaybeUninit;
use std::rc::Rc;

struct Log<'a>(u32, &'a RefCell<Vec<u32>>);

impl<'a> Drop for Log<'a> {
    fn drop(&mut self) {
        self.1.borrow_mut().push(self.0);
    }
}

fn three(log: &RefCell<Vec<u32>>) -> Vec<Log<'_>> {
    vec![Log(1, log), Log(2, log), Log(3, log)]
}

fn digits(log: RefCell<Vec<u32>>) -> u32 {
    log.into_inner().iter().fold(0, |n, x| n * 10 + x)
}

struct Up {
    n: u32,
    to: u32,
}

impl Iterator for Up {
    type Item = u32;
    fn next(&mut self) -> Option<u32> {
        if self.n < self.to {
            self.n += 1;
            Some(self.n)
        } else {
            None
        }
    }
}

impl DoubleEndedIterator for Up {
    fn next_back(&mut self) -> Option<Self::Item> {
        if self.n < self.to {
            self.to -= 1;
            Some(self.to + 1)
        } else {
            None
        }
    }
}

pub fn case_sum() -> u32 {
    let a = [1u32, 2, 3];
    let s: u32 = a.iter().sum();
    let b: Box<[u32]> = Box::new([4, 5]);
    s + b.iter().sum::<u32>() + a.into_iter().sum::<u32>() + a.iter().product::<u32>()
}

pub fn case_sum_overflow() -> u8 {
    [200u8, 100].iter().sum()
}

pub fn case_sum_of_literals() -> u64 {
    (1..=4).sum::<u64>() + (0..3).map(|x| x * 10).sum::<u64>()
}

pub fn case_fold() -> u64 {
    let b = Box::new([1u8, 2, 3]);
    b.iter().fold(0, |n, x| n * 10 + *x as u64)
}

pub fn case_enumerate() -> usize {
    let mut a = [5usize, 6, 7];
    for (i, x) in a.iter_mut().enumerate() {
        *x += i * 10;
    }
    a[0] * 10000 + a[1] * 100 + a[2]
}

pub fn case_enumerate_uninit() -> i32 {
    let mut a: [MaybeUninit<Box<i32>>; 3] = [const { MaybeUninit::uninit() }; 3];
    for (i, x) in a.iter_mut().enumerate() {
        x.write(Box::new(i as i32 + 1));
    }
    let mut n = 0;
    for x in a.iter_mut().rev() {
        n = n * 10 + **unsafe { x.assume_init_ref() };
        unsafe {
            x.assume_init_drop();
        }
    }
    n
}

pub fn case_rev() -> usize {
    let a = [5usize, 6];
    let mut n = 0;
    for (i, x) in a.iter().enumerate().rev() {
        n = n * 100 + i * 10 + x;
    }
    for (i, x) in a.iter().rev().enumerate() {
        n = n * 100 + i * 10 + x;
    }
    n
}

pub fn case_both_ends() -> i32 {
    let a = [1, 2, 3, 4, 5];
    let mut it = a.iter();
    let x = it.next().unwrap();
    let y = it.next_back().unwrap();
    let z = it.nth(1).unwrap();
    x * 1000 + y * 100 + z * 10 + it.len() as i32
}

pub fn case_count() -> usize {
    let v = vec![1u8, 2, 3];
    v.iter().count() * 100 + (2..9).count() * 10 + v.into_iter().count()
}

pub fn case_for_each() -> i32 {
    let mut n = 0;
    let mut a = [1, 2, 3];
    a.iter_mut().for_each(|x| *x += 1);
    vec![5, 6].into_iter().for_each(|x| n = n * 10 + x);
    a.iter().for_each(|x| n = n * 10 + *x);
    n
}

pub fn case_map() -> i32 {
    let mut calls = 0;
    let a = [1, 2, 3];
    let s: i32 = a.iter().map(|x| x * 2).rev().map(|x| x + 1).fold(0, |n, x| n * 10 + x);
    let _unused = a.iter().map(|_| calls += 1);
    s * 10 + calls
}

pub fn case_collect() -> usize {
    let v: Vec<u32> = (0..5).map(|x| x * x).collect();
    let w = v.iter().rev().collect::<Vec<_>>();
    let boxes: Vec<Box<u32>> = v.iter().map(|x| Box::new(*x)).collect();
    let back: Vec<u32> = boxes.into_iter().map(|b| *b + 1).collect();
    v.capacity() * 1000 + *w[0] as usize * 10 + back[1] as usize
}

pub fn case_filter() -> i32 {
    let v = vec![0, 1, 2];
    let w = v.iter().map(|x| x * 2).filter(|x| *x > 1).collect::<Vec<_>>();
    w[0] * 100 + w[1] * 10 + w.capacity() as i32
}

pub fn case_copied() -> i32 {
    let a = [1, 2, 3];
    let v = vec![Rc::new(1), Rc::new(2)];
    let w: Vec<Rc<i32>> = v.iter().cloned().collect();
    a.iter().copied().last().unwrap() * 100 + Rc::strong_count(&v[0]) as i32 * 10 + w.len() as i32
}

pub fn case_search() -> usize {
    let a = [1, 2, 3, 4];
    let mut it = a.iter();
    let p = it.position(|x| *x == 2).unwrap();
    let q = it.any(|x| *x == 3);
    p * 1000 + it.len() * 100 + q as usize * 10 + a.iter().all(|x| *x < 4) as usize
}

pub fn case_generic() -> usize {
    fn ends<T: Clone>(s: &[T]) -> Vec<T> {
        s.iter().rev().cloned().collect()
    }
    let v = ends(&[vec![1], vec![2, 3]]);
    v[0].len() * 10 + v.len()
}

pub fn case_empty_values() -> usize {
    let v = vec![(), (), ()];
    let w: Vec<()> = v.iter().rev().map(|x| *x).collect();
    v.into_iter().count() * 10 + w.len()
}

pub fn case_function_as_argument() -> i32 {
    #[derive(Clone, Copy)]
    struct W(i32);
    fn twice(x: &i32) -> i32 {
        *x * 2
    }
    let v: Vec<W> = [1, 2].iter().map(twice).map(W).collect();
    v[0].0 * 10 + v[1].0
}

pub fn case_drops_of_count() -> u32 {
    let log = RefCell::new(vec![]);
    three(&log).into_iter().count();
    digits(log)
}

pub fn case_drops_of_last() -> u32 {
    let log = RefCell::new(vec![]);
    {
        let _x = three(&log).into_iter().last();
        log.borrow_mut().push(9);
    }
    digits(log)
}

pub fn case_drops_of_any() -> u32 {
    let log = RefCell::new(vec![]);
    {
        let mut it = three(&log).into_iter();
        it.any(|x| x.0 == 1);
        log.borrow_mut().push(9);
    }
    digits(log)
}

pub fn case_drops_of_rev() -> u32 {
    let log = RefCell::new(vec![]);
    {
        let mut it = three(&log).into_iter().rev();
        it.next();
        log.borrow_mut().push(9);
    }
    digits(log)
}

pub fn case_drops_of_filter() -> u32 {
    let log = RefCell::new(vec![]);
    {
        let _v: Vec<Log> = three(&log).into_iter().filter(|x| x.0 != 2).collect();
        log.borrow_mut().push(9);
    }
    digits(log)
}

pub fn case_drops_of_map() -> u32 {
    let log = RefCell::new(vec![]);
    {
        let _v: Vec<Log> = three(&log).into_iter().map(|x| Log(x.0 + 3, &log)).collect();
        log.borrow_mut().push(9);
    }
    digits(log)
}

pub fn case_range() -> usize {
    let r = 1..4;
    let mut n = r.len();
    n = n * 10 + r.contains(&3) as usize;
    n = n * 10 + r.is_empty() as usize;
    for i in r.clone() {
        n = n * 10 + i;
    }
    for i in r.rev() {
        n = n * 10 + i;
    }
    n
}

pub fn case_range_as_iterator() -> usize {
    let mut r = 1..6;
    let a = r.next().unwrap();
    let b = r.next_back().unwrap();
    r.start += 1;
    a * 1000 + b * 100 + r.start * 10 + r.end
}

pub fn case_range_by_reference() -> u32 {
    let mut n = 0;
    let mut r = 0..9;
    for x in &mut r {
        n += x;
        if x == 2 {
            break;
        }
    }
    for x in r.by_ref() {
        n += x;
        if x == 4 {
            break;
        }
    }
    n * 10 + r.start
}

pub fn case_ranges_of_types() -> usize {
    let bytes = (0..=255u8).count() + (-128..=127i8).rev().count();
    let chars = ('a'..='e').count() * 10 + ('\u{D7FE}'..'\u{E002}').rev().count();
    let empty = (5..2).count() + (5..=2).count();
    let last = (i64::MAX - 2..i64::MAX).map(|x| i64::MAX - x).sum::<i64>();
    bytes * 1000 + chars * 10 + empty + last as usize
}

pub fn case_range_from() -> u32 {
    let mut n = 0;
    for x in 5.. {
        n = n * 10 + x;
        if x == 7 {
            break;
        }
    }
    let mut r = 1..;
    r.next();
    n * 10 + r.start
}

pub fn case_range_from_overflow() -> usize {
    let mut n = 0;
    for _ in 253u8.. {
        n += 1;
    }
    n
}

pub fn case_written_iterator() -> u32 {
    let s = Up { n: 0, to: 4 }.map(|x| x * 100).sum::<u32>();
    let r = Up { n: 0, to: 3 }.rev().fold(0, |n, x| n * 10 + x);
    s + r + Up::count(Up { n: 0, to: 4 }) as u32
}

pub fn case_capacity() -> usize {
    let v: Vec<u32> = Up { n: 0, to: 2 }.collect();
    let w: Vec<u32> = Up { n: 0, to: 5 }.collect();
    let u: Vec<u32> = Up { n: 0, to: 0 }.collect();
    v.capacity() * 100 + w.capacity() * 10 + u.capacity()
}

pub fn case_function_of_the_type() -> usize {
    struct Down(usize);
    impl Iterator for Down {
        type Item = usize;
        fn next(&mut self) -> Option<usize> {
            if self.0 == 0 {
                return None;
            }
            self.0 -= 1;
            Some(self.0)
        }
    }
    impl Down {
        fn count(self) -> usize {
            100
        }
    }
    Down(3).count() + Down(3).map(|x| x).count()
}

pub fn case_panic_in_map() -> i32 {
    [1, 0].iter().map(|x| 10 / x).sum()
}
