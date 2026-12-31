// Q. a slice as one of another type, as far as it is aligned

#[repr(align(8))]
struct Aligned([u8; 32]);

pub fn case_smaller() -> usize {
    let a = [1u32, 2, 3];
    let (x, y, z) = unsafe { a.align_to::<u8>() };
    x.len() * 100 + y.len() * 10 + z.len()
}

pub fn case_larger() -> u32 {
    let mut a = Aligned([0; 32]);
    for i in 0..32 {
        a.0[i] = i as u8;
    }
    let (x, y, z) = unsafe { a.0[1..31].align_to::<u32>() };
    y[0] + x.len() as u32 + y.len() as u32 * 10 + z.len() as u32 * 100
}

pub fn case_other_size() -> usize {
    let a = Aligned([1; 32]);
    let (x, y, z) = unsafe { a.0[2..29].align_to::<[u16; 3]>() };
    x.len() * 100 + y.len() * 10 + z.len()
}

pub fn case_too_short() -> usize {
    let a = Aligned([1; 32]);
    let (x, y, z) = unsafe { a.0[1..3].align_to::<u64>() };
    x.len() * 100 + y.len() * 10 + z.len()
}

pub fn case_zero_size() -> usize {
    let a = [1u8, 2, 3];
    let (x, y, z) = unsafe { a.align_to::<()>() };
    x.len() * 100 + y.len() * 10 + z.len()
}

pub fn case_mut() -> u8 {
    let mut a = Aligned([0; 32]);
    let (x, y, z) = unsafe { a.0[3..20].align_to_mut::<u16>() };
    x[0] = 7;
    y[1] = 0x0203;
    z[0..].fill(9);
    a.0[3] * 10 + a.0[6] + a.0[7] + a.0[19]
}
