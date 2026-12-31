// L. try_from and try_into, expect of a Result, clone_from, filter_map
pub fn case_slice_to_array() -> (u32, u32) {
    let bytes = [1u8, 0, 0, 0, 7];
    let whole = u32::from_le_bytes(bytes[..4].try_into().unwrap());
    let short: Result<[u8; 4], _> = bytes[2..].try_into();
    (whole, short.map(u32::from_le_bytes).unwrap_or(5))
}

// The reference is to the elements of the slice.
pub fn case_slice_to_reference() -> (bool, i32) {
    let mut v = vec![1, 2, 3];
    let p = &raw const v[1];
    let a: &mut [i32; 2] = (&mut v[1..]).try_into().unwrap();
    a[0] = 9;
    let same = p == a as *const [i32; 2] as *const i32;
    (same, v[1])
}

fn read(bytes: &[u8]) -> Option<u16> {
    let pair: [u8; 2] = bytes.try_into().ok()?;
    Some(u16::from_be_bytes(pair))
}

fn read_or(bytes: &[u8], error: i32) -> Result<u16, i32> {
    let pair = <[u8; 2]>::try_from(bytes).map_err(|_| error)?;
    Ok(u16::from_be_bytes(pair))
}

pub fn case_with_a_question_mark() -> (u16, bool, i32) {
    (read(&[1, 2]).unwrap(), read(&[1]).is_none(), read_or(&[1, 2, 3], 4).unwrap_err())
}

pub fn case_owners() -> (i32, usize, i32) {
    let v = vec![Box::new(1), Box::new(2)];
    let a: [Box<i32>; 2] = v.try_into().unwrap();
    let r: Result<[i32; 3], Vec<i32>> = vec![1, 2].try_into();
    let b: Box<[i32; 2]> = vec![4, 5].into_boxed_slice().try_into().unwrap();
    (*a[1], r.unwrap_err().len(), b[1])
}

pub fn case_integers() -> (u8, bool, bool, bool, usize) {
    let a: u8 = 5i32.try_into().unwrap();
    let b: Result<u8, _> = 300i32.try_into();
    (a, b.is_err(), i8::try_from(128u8).is_err(), i128::try_from(u128::MAX).is_err(), usize::try_from(3u64).unwrap())
}

pub fn case_expect() -> (i32, i32) {
    let a: Result<i32, String> = Ok(4);
    let b: Result<String, i32> = Err(5);
    (a.expect("a number"), b.expect_err("an error"))
}

// The block of the vector and of the box is used again.
pub fn case_clone_from_keeps_the_block() -> (bool, bool, i32) {
    let mut v = Vec::with_capacity(8);
    v.push(1);
    let p = v.as_ptr();
    v.clone_from(&vec![1, 2, 3]);
    let mut b = Box::new(1);
    let q = &raw const *b;
    b.clone_from(&Box::new(5));
    (p == v.as_ptr(), q == &raw const *b, v[2] + *b)
}

struct Number(i32);

impl Clone for Number {
    fn clone(&self) -> Number {
        Number(self.0)
    }
    fn clone_from(&mut self, other: &Number) {
        self.0 = other.0 * 10;
    }
}

#[derive(Clone)]
struct Holder(Number);

// `derive(Clone)` does not call the `clone_from` of the fields, but `Vec` and `Option` do.
pub fn case_clone_from_of_the_parts() -> (i32, i32, i32, i32) {
    let mut v = vec![Number(1)];
    v.clone_from(&vec![Number(2), Number(3)]);
    let mut o = Some(Number(1));
    o.clone_from(&Some(Number(4)));
    let mut h = Holder(Number(1));
    h.clone_from(&Holder(Number(5)));
    (v[0].0, v[1].0, o.unwrap().0, h.0.0)
}

fn assign<T: Clone>(to: &mut T, from: &T) {
    to.clone_from(from)
}

pub fn case_clone_from_in_a_generic_function() -> (i32, i32) {
    let mut a = 1;
    assign(&mut a, &2);
    let mut b = Number(1);
    assign(&mut b, &Number(2));
    (a, b.0)
}

pub fn case_filter_map() -> (i32, i32) {
    let mut v = vec![Some(1), None, Some(3)];
    v.iter_mut().filter_map(|x| x.as_mut()).for_each(|x| *x += 1);
    let last = v.iter().filter_map(|x| x.as_ref()).rev().next().copied().unwrap();
    (v.iter().filter_map(|x| *x).sum(), last)
}
