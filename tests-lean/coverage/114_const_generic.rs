// 114. Generics / Generic Item / Const Generic: struct Buf<const N: usize> { a: [u8; N] }

struct Buf<const N: usize> {
    a: [u8; N],
}

fn size<const N: usize>(b: &Buf<N>) -> usize {
    b.a.len() + N
}

pub fn case_sizes() -> usize {
    size(&Buf { a: [0; 3] }) * 10 + size(&Buf::<2> { a: [1, 2] })
}
