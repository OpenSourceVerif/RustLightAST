// 022. Types / Conversion / Unsizing Coercion: &[T; N] → &[T], Box<[T; N]> → Box<[T]>, &T → &dyn Trait

fn last(s: &[u8]) -> u8 {
    s[2]
}

fn run(f: &dyn Fn() -> u8) -> u8 {
    f()
}

pub fn case_array_to_slice() -> u8 {
    last(&[1, 2, 3])
}

pub fn case_closure_to_dyn() -> u8 {
    let f = || 6u8;
    run(&f)
}
