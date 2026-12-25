// 187. Module & Global / Global Item / Constant: const N: usize = 10;

const N: usize = 2;
const M: i32 = 5 * K + 1;
const K: i32 = 3;
const T: (i32, [u8; 3]) = (7, [1, 2, 3]);
const R: &[u8; 2] = &[8, 9];

pub fn case_values() -> i32 {
    M * 10 + T.0
}

pub fn case_index() -> u8 {
    T.1[N] * 10 + R[1]
}

pub fn case_new_copy_each_time() -> i32 {
    let mut t = T;
    t.0 = 1;
    t.0 * 10 + T.0
}
