// L. Ranges as arguments and as indices

use std::ops::Range;

struct Part {
    range: Range<usize>,
    bytes: Vec<u8>,
}

impl Part {
    fn get(&self) -> &[u8] {
        &self.bytes[self.range.clone()]
    }
    fn get_mut(&mut self) -> &mut [u8] {
        unsafe { self.bytes.get_unchecked_mut(self.range.start..self.range.end) }
    }
}

pub fn case_get() -> usize {
    let s = [1usize, 2, 3, 4, 5];
    let t = s.get(1..3).unwrap();
    let outside = [s.get(1..6), s.get(6..), s.get(..=5), s.get(..=usize::MAX), s.get(1..=usize::MAX)];
    let mut n = 0;
    for x in outside {
        n += x.is_none() as usize;
    }
    n * 100 + t[0] * 10 + t.len()
}

pub fn case_get_kinds() -> usize {
    let v = vec![1, 2, 3, 4, 5];
    let len = |s: Option<&[i32]>| s.unwrap().len();
    len(v.get(..)) * 100000
        + len(v.get(1..)) * 10000
        + len(v.get(..2)) * 1000
        + len(v.get(1..=3)) * 100
        + len(v.get(..=0)) * 10
        + len(v.get(5..))
}

pub fn case_get_mut() -> i32 {
    let mut v = vec![1, 2, 3, 4];
    if let Some(t) = v.get_mut(1..3) {
        t[0] = 9;
        t[1] += 1;
    }
    v[1] * 10 + v[2]
}

pub fn case_get_unchecked() -> i32 {
    let mut s = [1, 2, 3, 4, 5];
    let (a, b) = (1, 3);
    unsafe {
        s.get_unchecked_mut(a..b)[1] = 7;
        s.get_unchecked_mut(3..).reverse();
    }
    let t = unsafe { s.get_unchecked(2..=3) };
    t[0] * 10 + t[1]
}

pub fn case_halves() -> i32 {
    fn halves<T>(s: &mut [T], mid: usize) -> (&mut [T], &mut [T]) {
        assert!(mid <= s.len());
        let n = s.len();
        let p: *mut [T] = s;
        unsafe { ((&mut *p).get_unchecked_mut(..mid), std::slice::from_raw_parts_mut((p as *mut T).add(mid), n - mid)) }
    }
    let mut a = [1, 2, 3];
    let (x, _) = halves(&mut a, 1);
    x[0] = 5;
    a[0]
}

pub fn case_copy_within() -> i32 {
    let mut a = [1, 2, 3, 4, 5];
    a.copy_within(1..3, 0);
    a.copy_within(3.., 1);
    a.iter().fold(0, |n, x| n * 10 + x)
}

pub fn case_copy_within_outside() -> i32 {
    let mut a = [1, 2, 3, 4, 5];
    a.copy_within(1..3, 4);
    a[0]
}

pub fn case_variable() -> usize {
    let s = [1usize, 2, 3, 4];
    let r = 1..3;
    let t = &s[r];
    t.len() * 10 + t[0]
}

pub fn case_variable_mut() -> i32 {
    let mut v = vec![1, 2, 3, 4];
    let r = 1..3;
    v[r][1] = 9;
    let r = ..2;
    v[r].reverse();
    let r = r;
    v[r][0] * 100 + v[1] * 10 + v[2]
}

pub fn case_variable_kinds() -> usize {
    let s = [1, 2, 3, 4];
    let from = 3..;
    let all = ..;
    let to = ..=1;
    s[from].len() * 100 + s[all].len() * 10 + s[to].len()
}

pub fn case_value() -> usize {
    fn middle(n: usize) -> Range<usize> {
        1..n - 1
    }
    let v = vec![1, 2, 3, 4];
    v[middle(v.len())].len() * 10 + "hello"[middle(5)].len()
}

pub fn case_field() -> usize {
    let mut p = Part { range: 1..3, bytes: vec![1, 2, 3, 4] };
    p.get_mut()[0] = 9;
    p.range.end += 1;
    p.get()[0] as usize * 10 + p.get().len()
}

pub fn case_after_use() -> usize {
    let v = vec![1, 2, 3];
    let mut r = 1..=2;
    r.next();
    r.next();
    v.get(r).unwrap().len()
}

pub fn case_variable_outside() -> usize {
    let s = [1, 2, 3, 4];
    let r = 1..7;
    s[r].len()
}

pub fn case_variable_order() -> usize {
    let s = [1, 2, 3, 4];
    let r = 3..1;
    s[r].len()
}
