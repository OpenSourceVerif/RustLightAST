// The number `N` belongs to the type, and is not known in the body of the function.

struct Buffer<T, const N: usize> {
    data: [T; N],
}

impl<T, const N: usize> Buffer<T, N> {
    fn from(data: [T; N]) -> Self {
        Buffer { data }
    }

    fn first(&mut self) -> &mut T {
        &mut self.data[0]
    }
}

impl Buffer<u8, 4> {
    fn word(&self) -> u32 {
        4
    }
}

fn same<const N: usize>(_: [u8; N], _: [u8; N]) {}

// expect: rejected E0308
pub fn case_other_length() {
    let _b: Buffer<i32, 3> = Buffer::from([1, 2]);
}

// expect: rejected E0308
pub fn case_other_type() {
    let a = Buffer::from([1, 2]);
    let _b: Buffer<i32, 3> = a;
}

// expect: rejected E0308
pub fn case_two_lengths() {
    same([1, 2], [1, 2, 3]);
}

// expect: rejected E0599
pub fn case_method_of_another_length() -> u32 {
    let b = Buffer { data: [0u8; 5] };
    b.word()
}

// expect: rejected E0107
pub fn case_number_left_out() {
    let _b: Buffer<i32> = Buffer::from([1, 2]);
}

// expect: rejected E0747
pub fn case_type_for_number() {
    let _b: Buffer<i32, i32>;
}

// expect: rejected E0747
pub fn case_number_for_type() {
    let _b: Buffer<2, 2>;
}

// expect: rejected E0308
pub fn case_not_for_every_number() -> i32 {
    fn three<const N: usize>() -> [i32; N] {
        [0; 3]
    }
    three::<3>()[0]
}

// expect: rejected E0277
pub fn case_not_copy() -> usize {
    fn all<T, const N: usize>(x: T) -> [T; N] {
        [x; N]
    }
    all::<i32, 1>(3).len()
}

// expect: rejected E0499
pub fn case_borrowed_twice() -> i32 {
    let mut b = Buffer::from([1, 2]);
    let x = b.first();
    let y = b.first();
    *x + *y
}
