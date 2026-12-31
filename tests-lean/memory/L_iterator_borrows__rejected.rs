// L. A written `impl Iterator`: moves and borrows

struct Up(u32);

impl Iterator for Up {
    type Item = u32;
    fn next(&mut self) -> Option<u32> {
        self.0 += 1;
        Some(self.0)
    }
}

struct Iter<'a, T> {
    slice: &'a [T],
    at: usize,
}

impl<'a, T> Iterator for Iter<'a, T> {
    type Item = &'a T;
    fn next(&mut self) -> Option<&'a T> {
        let x = self.slice.get(self.at);
        self.at += 1;
        x
    }
}

// expect: rejected E0382
pub fn case_use_after_for() -> u32 {
    let u = Up(0);
    for x in u {
        if x == 3 {
            break;
        }
    }
    u.0
}

// expect: rejected E0382
pub fn case_reference_after_for() -> u32 {
    let mut u = Up(0);
    let r = &mut u;
    for x in r {
        if x == 3 {
            break;
        }
    }
    r.0
}

// expect: rejected E0596
pub fn case_next_of_immutable() -> u32 {
    let u = Up(0);
    u.next().unwrap()
}

// expect: rejected E0502
pub fn case_item_outlives_the_iterator() -> u32 {
    let mut v = vec![1, 2];
    let mut i = Iter { slice: &v, at: 0 };
    let a = i.next().unwrap();
    v.push(3);
    *a
}

// expect: rejected E0499
pub fn case_next_in_the_loop() -> u32 {
    let mut u = Up(0);
    for x in &mut u {
        if u.next().unwrap() > x {
            return x;
        }
    }
    0
}

struct Holder {
    up: Up,
}

// expect: rejected E0507
pub fn case_for_over_a_borrowed_field() -> u32 {
    let mut h = Holder { up: Up(0) };
    let r = &mut h;
    for x in r.up {
        return x;
    }
    0
}
