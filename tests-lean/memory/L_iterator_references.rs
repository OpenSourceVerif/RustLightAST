// L. A `&mut` of an iterator is an iterator
struct Up(u32);

impl Iterator for Up {
    type Item = u32;
    fn next(&mut self) -> Option<u32> {
        self.0 += 1;
        if self.0 < 6 { Some(self.0) } else { None }
    }
}

pub fn case_the_rest_is_left() -> (i32, usize) {
    let v = vec![1, 2, 3];
    let mut it = v.iter();
    let mut n = 0;
    (&mut it).filter_map(|x| if *x < 3 { Some(x) } else { None }).next();
    (&mut it).for_each(|x| n = n * 10 + *x);
    (n, it.len())
}

// The reference is borrowed again for each call.
pub fn case_used_twice() -> (i32, i32) {
    let v = vec![1, 2, 3, 4];
    let mut it = v.iter();
    let r = &mut it;
    let a = r.filter(|x| **x > 1).next().copied().unwrap();
    let b = r.map(|x| *x * 10).sum();
    (a, b)
}

fn first<'a>(it: &mut std::slice::Iter<'a, i32>) -> &'a i32 {
    it.filter(|x| **x > 1).next().unwrap()
}

// What it gives is borrowed from the vector, not from the iterator.
pub fn case_items_outlive_the_reference() -> i32 {
    let v = vec![1, 2, 3];
    let mut it = v.iter();
    let a = first(&mut it);
    let b = first(&mut it);
    *a * 10 + *b
}

pub fn case_from_both_ends() -> i32 {
    let mut v = vec![1, 2, 3, 4];
    let mut it = v.iter_mut();
    for x in (&mut it).rev() {
        *x *= 2;
        if *x == 6 {
            break;
        }
    }
    for x in it {
        *x += 100;
    }
    v[0] * 7 + v[1] * 5 + v[2] * 3 + v[3]
}

pub fn case_of_the_crate() -> (u32, usize, u32) {
    let mut up = Up(0);
    let r = &mut up;
    r.next();
    let mut v: Vec<u32> = r.enumerate().map(|(i, x)| i as u32 + x).filter(|x| x % 2 == 0).collect();
    v.extend(&mut Up(3));
    (v.iter().fold(0, |n, x| n * 10 + x), r.size_hint().0, up.0)
}

// The iterator owns the elements that are left.
pub fn case_owners() -> (i32, i32) {
    let mut it = vec![Box::new(1), Box::new(2), Box::new(3)].into_iter();
    let some: Vec<Box<i32>> = it.by_ref().filter(|x| **x != 2).collect();
    (some.len() as i32, some.iter().map(|b| **b).sum::<i32>() + it.count() as i32)
}
