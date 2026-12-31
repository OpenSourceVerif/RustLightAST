// L. Items in the blocks of a function: `use`, `type`, constants, statics and modules

mod tools {
    pub fn answer() -> u32 {
        42
    }

    pub mod deep {
        pub struct Pin(pub u32);

        impl Pin {
            pub fn get(&self) -> u32 {
                self.0
            }
        }
    }

    pub fn use_super() -> u32 {
        use super::*;
        plain() + answer()
    }
}

enum Color {
    Red,
    Mixed(u8),
}

fn plain() -> u32 {
    1
}

/// What `use std::mem::swap` hides in a block.
fn swap(a: &mut u32, _b: &mut u32) {
    *a += 100;
}

pub fn case_use() -> u32 {
    let mut a = 1;
    let mut b = 2;
    use std::mem::swap;
    swap(&mut a, &mut b);
    a * 10 + b
}

pub fn case_use_in_an_inner_block() -> u32 {
    let mut a = 1;
    let mut b = 2;
    {
        use std::mem::swap;
        swap(&mut a, &mut b);
    }
    swap(&mut a, &mut b);
    a * 10 + b
}

pub fn case_use_of_a_glob() -> u32 {
    let mut a = 1;
    let mut b = 2;
    {
        use std::mem::*;
        swap(&mut a, &mut b);
        a += size_of::<u16>() as u32;
    }
    a * 10 + b
}

pub fn case_use_of_the_crate() -> u32 {
    use crate::tools::deep;
    use deep::Pin;
    use tools::answer as get;
    Pin(3).get() + deep::Pin(4).get() + get()
}

pub fn case_use_of_super() -> u32 {
    tools::use_super()
}

pub fn case_variants() -> u32 {
    use Color::*;
    let of = |c: Color| match c {
        Red => 1u32,
        Mixed(n) => n as u32,
    };
    of(Red) + of(Mixed(5))
}

pub fn case_variants_of_a_local_enum() -> u32 {
    enum Step {
        Up(u32),
        Down,
    }
    use Step::{Down, Up as Rise};
    let mut level = 5;
    for s in [Rise(3), Down, Down] {
        match s {
            Rise(n) => level += n,
            Down => level -= 1,
        }
    }
    level
}

pub fn case_alias() -> usize {
    type Row = [Cell; 3];
    type Cell = u16;
    let r: Row = [1, 2, 3];
    r[2] as usize + std::mem::size_of::<Row>()
}

pub fn case_constants() -> u32 {
    const fn next(n: u32) -> u32 {
        n + 1
    }
    const LEN: usize = 3;
    const START: u32 = next(4);
    struct Table {
        cells: [u32; LEN],
    }
    static BASE: Table = Table { cells: [START; LEN] };
    BASE.cells[2] + LEN as u32
}

pub fn case_statics_of_two_blocks() -> u32 {
    let a = {
        static mut N: u32 = 1;
        unsafe {
            N += 1;
            N
        }
    };
    let b = {
        static mut N: u32 = 1;
        unsafe {
            N += 5;
            N
        }
    };
    a * 10 + b
}

const FROM_A_BLOCK: u32 = {
    struct Parts {
        a: u32,
        b: u32,
    }
    let p = Parts { a: 1, b: 2 };
    p.a + p.b
};

pub fn case_items_in_a_constant() -> u32 {
    FROM_A_BLOCK
}

pub fn case_an_item_hides_a_variable() -> u32 {
    let n = 1;
    let inner = {
        const n: u32 = 5;
        n
    };
    let answer = || 3;
    let imported = {
        use tools::answer;
        answer()
    };
    inner * 100 + imported + answer() + n
}

pub fn case_module() -> u32 {
    fn plain() -> u32 {
        10
    }
    mod local {
        pub struct S(pub u32);

        /// `super` is the module around the function.
        pub fn outer() -> u32 {
            super::plain()
        }
    }
    let s = local::S(local::outer());
    s.0 + plain() + self::plain()
}

pub fn case_after_let_else() -> u32 {
    let found: Option<u32> = None;
    let Some(n) = found else {
        struct Fallback(u32);
        return Fallback(3).0;
    };
    n
}
