// Functions of `Vec` that move elements by raw pointers.
use std::cell::Cell;

struct Noted<'a>(u32, &'a Cell<u32>);
impl Drop for Noted<'_> {
    fn drop(&mut self) { self.1.set(self.1.get() * 10 + self.0); }
}

fn number(v: &[u32]) -> u32 {
    let mut n = 0;
    for x in v { n = n * 10 + *x; }
    n
}

pub fn case_extract_if() -> (u32, u32) {
    let mut v = vec![1u32, 2, 3, 4, 5, 6];
    let mut taken = Vec::new();
    for x in v.extract_if(.., |x| *x % 2 == 0) { taken.push(x); }
    (number(&v), number(&taken))
}

pub fn case_extract_if_range() -> (u32, u32) {
    let mut v = vec![1u32, 2, 3, 4, 5, 6];
    let mut n = 0;
    for x in v.extract_if(1..4, |x| { *x += 1; *x % 2 == 1 }) { n = n * 10 + x; }
    (number(&v), n)
}

pub fn case_extract_if_stopped() -> (u32, u32, usize) {
    let log = Cell::new(0);
    let mut v = vec![Noted(1, &log), Noted(2, &log), Noted(3, &log), Noted(4, &log)];
    {
        let mut it = v.extract_if(.., |x| x.0 % 2 == 1);
        let first = it.next().unwrap();
        log.set(log.get() * 10 + first.0);
    }
    let n = log.get();
    drop(v);
    (n, log.get(), 0)
}

pub fn case_dedup_by() -> (u32, u32) {
    let log = Cell::new(0);
    let mut v = vec![Noted(1, &log), Noted(1, &log), Noted(2, &log), Noted(3, &log), Noted(3, &log), Noted(3, &log), Noted(1, &log)];
    v.dedup_by(|a, b| a.0 == b.0);
    let mut n = 0;
    for x in &v { n = n * 10 + x.0; }
    (n, log.get())
}

pub fn case_dedup_by_changes() -> u32 {
    let mut v = vec![1u32, 2, 5, 6, 9];
    v.dedup_by(|a, b| if *a - *b == 1 { *b += 2; true } else { false });
    number(&v)
}

pub fn case_extend_from_within() -> (u32, u32) {
    let mut v = vec![1u32, 2, 3];
    v.extend_from_within(1..);
    let mut w = vec![Box::new(4u32), Box::new(5)];
    w.extend_from_within(..1);
    *w[0] = 9;
    (number(&v), *w[0] * 100 + *w[1] * 10 + *w[2])
}

pub fn case_into_flattened() -> (u32, usize, usize) {
    let mut v: Vec<[u32; 2]> = Vec::with_capacity(3);
    v.push([1, 2]);
    v.push([3, 4]);
    let w = v.into_flattened();
    let units = vec![[(); 3]; 2].into_flattened();
    (number(&w), w.capacity(), units.len())
}

pub fn case_into_flattened_empty_arrays() -> usize {
    let v: Vec<[u32; 0]> = vec![[]; 4];
    v.into_flattened().len()
}

pub fn case_shrink() -> (usize, usize, u32) {
    let mut v: Vec<u32> = Vec::with_capacity(10);
    v.extend_from_slice(&[1, 2, 3]);
    v.shrink_to(5);
    let c = v.capacity();
    v.shrink_to_fit();
    (c, v.capacity(), number(&v))
}

pub fn case_pop_if() -> (bool, u32, usize) {
    let mut v = vec![1u32, 2, 3];
    let none = v.pop_if(|x| *x > 5).is_none();
    let x = v.pop_if(|x| { *x *= 2; *x == 6 }).unwrap();
    (none, x, v.len())
}

pub fn case_into_raw_parts() -> (usize, u32) {
    let mut v: Vec<u32> = Vec::with_capacity(4);
    v.push(7);
    let (p, len, capacity) = v.into_raw_parts();
    unsafe {
        p.add(1).write(8);
        let v = Vec::from_raw_parts(p, len + 1, capacity);
        (v.capacity(), number(&v))
    }
}

pub fn case_extend() -> (u32, usize) {
    let mut v = vec![1u32];
    v.extend(vec![2, 3]);
    v.extend([4]);
    v.extend(5..7);
    v.extend([7u32, 8].iter().copied());
    v.extend(Some(9u32).into_iter().filter(|_| false));
    (number(&v), v.len())
}

pub fn case_extend_moves_values() -> u32 {
    let log = Cell::new(0);
    let mut v = vec![Noted(1, &log)];
    v.extend(vec![Noted(2, &log), Noted(3, &log)]);
    v.remove(1);
    drop(v);
    log.get()
}

pub fn case_rest_as_slice() -> (u32, u32, u32) {
    let mut v = vec![1u32, 2, 3, 4, 5];
    let a = {
        let mut d = v.drain(1..4);
        d.next();
        number(d.as_slice())
    };
    let mut it = v.into_iter();
    it.next();
    it.as_mut_slice()[0] = 8;
    let b = number(it.as_slice());
    (a, b, it.next().unwrap())
}

pub fn case_iterator_as_slice() -> (u32, u32) {
    let mut a = [1u32, 2, 3];
    let mut it = a.iter();
    it.next();
    let n = number(it.as_slice());
    let mut it = a.iter_mut();
    it.next_back();
    it.into_slice()[1] = 7;
    (n, number(&a))
}

pub fn case_extend_by_reference() -> (u32, usize) {
    let mut v = vec![1u32];
    v.extend(&[2, 3]);
    v.extend([4u32, 5].iter());
    let w = vec![6u32];
    v.extend(&w);
    (number(&v), v.capacity())
}
