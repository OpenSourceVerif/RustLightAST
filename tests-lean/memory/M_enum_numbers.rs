// The number that tells the variant, where the largest variant has a place for it.

#[derive(Clone, Copy)]
pub enum N { A, B(bool), C }

#[derive(Clone, Copy)]
pub enum M { A, B(Option<bool>), C, D }

pub fn case_one_level() -> u32 {
    let mut n = 0;
    for x in &[0u8, 1, 2, 4] {
        let p = x as *const u8 as *const N;
        n = n * 10 + unsafe { match *p { N::A => 1, N::B(false) => 2, N::B(true) => 3, N::C => 4 } };
    }
    n
}

pub fn case_two_levels() -> u32 {
    let mut n = 0;
    for x in &[0u8, 1, 2, 3, 5, 6] {
        let p = x as *const u8 as *const M;
        n = n * 10 + unsafe { match *p { M::A => 1, M::B(Some(_)) => 2, M::B(None) => 3, M::C => 4, M::D => 5 } };
    }
    n
}

// Nothing asks for the variant.
pub fn case_not_read() -> u32 {
    let x = 3u8;
    let p = &raw const x as *const N;
    unsafe { match *p { _ => 7 } }
}
