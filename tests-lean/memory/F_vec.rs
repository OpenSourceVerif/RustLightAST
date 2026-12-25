// F. Vec

pub fn case_push_and_index() -> i32 {
    let mut v: Vec<i32> = Vec::new();
    v.push(1);
    v.push(2);
    v[0] = 5;
    v[0] * 10 + v[1]
}

pub fn case_pop() -> i32 {
    let mut v: Vec<i32> = Vec::new();
    v.push(1);
    v.push(2);
    let x: Option<i32> = v.pop();
    let y: Option<i32> = v.pop();
    let z: Option<i32> = v.pop();
    match (x, y, z) {
        (Some(x), Some(y), None) => x * 10 + y,
        _ => 0,
    }
}

// The elements move to a new block several times.
pub fn case_growth() -> i32 {
    let mut v: Vec<i32> = Vec::new();
    let mut i: i32 = 0;
    while i < 40 {
        v.push(i);
        i += 1;
    }
    v[0] + v[7] + v[39]
}

pub fn case_owners_as_elements() -> i32 {
    let mut v: Vec<Box<i32>> = Vec::new();
    v.push(Box::new(1));
    v.push(Box::new(2));
    v[0] = Box::new(3);
    let b: Box<i32> = v.remove(1);
    *b * 10 + *v[0]
}

// The length is read before the mutable borrow for the push counts.
pub fn case_push_the_length() -> i32 {
    let mut v: Vec<usize> = Vec::new();
    v.push(v.len());
    v.push(v.len());
    v[0] as i32 * 10 + v[1] as i32
}

pub fn case_slices() -> i32 {
    let mut v: Vec<i32> = Vec::new();
    v.push(1);
    v.push(2);
    v.push(3);
    let s: &mut [i32] = &mut v[1..];
    s[0] = 7;
    let t: &[i32] = &v[..];
    t[1] * 10 + t.len() as i32
}

pub fn case_index_out_of_bounds() -> i32 {
    let mut v: Vec<i32> = Vec::with_capacity(4);
    v.push(1);
    v[1]
}
