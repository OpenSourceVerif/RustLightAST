// Parts of a slice of a given length: each is a reference of its own.
fn number(v: &[u32]) -> u32 {
    let mut n = 0;
    for x in v { n = n * 10 + *x; }
    n
}

pub fn case_chunks() -> (u32, u32, usize) {
    let a = [1u32, 2, 3, 4, 5];
    let mut it = a.chunks(2);
    let n = it.len();
    let last = it.next_back().unwrap();
    let first = it.next().unwrap();
    (number(first), number(last), n)
}

pub fn case_chunks_mut_together() -> u32 {
    let mut a = [1u32, 2, 3, 4, 5];
    let mut it = a.chunks_mut(2);
    let x = it.next().unwrap();
    let y = it.next().unwrap();
    let z = it.next().unwrap();
    std::mem::swap(&mut x[0], &mut z[0]);
    y[1] = 9;
    x[1] = 8;
    number(&a)
}

pub fn case_chunks_mut_from_the_back() -> u32 {
    let mut a = [1u32, 2, 3, 4, 5];
    for (i, c) in a.chunks_mut(3).rev().enumerate() { c[0] += 10 * (i as u32 + 1) / 10; }
    number(&a)
}

pub fn case_chunks_exact() -> (u32, u32) {
    let a = [1u32, 2, 3, 4, 5];
    let it = a.chunks_exact(2);
    let rest = number(it.remainder());
    let mut n = 0;
    for c in it { n = n * 100 + number(c); }
    (n, rest)
}

pub fn case_chunks_exact_mut() -> u32 {
    let mut a = [1u32, 2, 3, 4, 5];
    let mut it = a.chunks_exact_mut(2);
    it.next().unwrap()[0] = 7;
    it.into_remainder()[0] = 8;
    number(&a)
}

pub fn case_windows() -> (u32, usize) {
    let a = [1u32, 3, 6, 10];
    let mut n = 0;
    for w in a.windows(2) { n = n * 10 + (w[1] - w[0]); }
    (n, a.windows(5).count())
}

pub fn case_chunks_of_units() -> usize {
    let a = [(); 7];
    a.chunks(3).last().unwrap().len()
}

pub fn case_rotate() -> (u32, u32) {
    let mut a = [1u32, 2, 3, 4, 5];
    a.rotate_left(2);
    let n = number(&a);
    a[1..4].rotate_right(1);
    (n, number(&a))
}

pub fn case_flattened() -> (u32, u32) {
    let mut a = [[1u32, 2], [3, 4]];
    a.as_flattened_mut()[2] = 8;
    (number(a.as_flattened()), a[1][0])
}

pub fn case_disjoint() -> u32 {
    let mut a = [1u32, 2, 3, 4];
    let [x, y] = a.get_disjoint_mut([3, 0]).ok().unwrap();
    std::mem::swap(x, y);
    *x += 4;
    number(&a)
}

pub fn case_disjoint_refused() -> (bool, bool) {
    let mut a = [1u32, 2, 3, 4];
    let out = a.get_disjoint_mut([1, 4]).is_err();
    (out, a.get_disjoint_mut([1, 2, 1]).is_err())
}

pub fn case_first_and_last_chunk() -> (u32, u32, bool) {
    let mut a = [1u32, 2, 3, 4, 5];
    let (first, rest) = a.split_first_chunk_mut::<2>().unwrap();
    first[1] = rest[0];
    rest[0] = 9;
    let (_, last) = a.split_last_chunk::<3>().unwrap();
    let n = last[0];
    *a.last_chunk_mut::<1>().unwrap() = [6];
    (number(&a), n, a.last_chunk::<6>().is_none())
}

pub fn case_clone_from_slice() -> u32 {
    let mut a = [Box::new(1u32), Box::new(2)];
    let b = [Box::new(3u32), Box::new(4)];
    a.clone_from_slice(&b);
    drop(b);
    *a[0] * 10 + *a[1]
}

pub fn case_fill_with() -> u32 {
    let mut a = [0u32; 4];
    let mut n = 0;
    a[1..].fill_with(|| { n += 1; n });
    number(&a)
}

pub fn case_partition_point() -> usize { [1u32, 3, 5, 7, 9].partition_point(|x| *x < 6) }

pub fn case_repeat() -> u32 {
    let mut a: [Box<u32>; 3] = std::array::repeat(Box::new(5u32));
    *a[1] = 6;
    *a[0] * 100 + *a[1] * 10 + *a[2]
}
