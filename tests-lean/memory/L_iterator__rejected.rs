// L. A written `impl Iterator`: types

struct Up(u32);

impl Iterator for Up {
    type Item = u32;
    fn next(&mut self) -> Option<u32> {
        self.0 += 1;
        Some(self.0)
    }
}

struct Other(u32);

// expect: rejected E0277
pub fn case_for_over_shared_reference() -> u32 {
    let u = Up(0);
    for x in &u {
        return x;
    }
    0
}

// expect: rejected E0277
pub fn case_for_over_another_type() -> u32 {
    for x in Other(0) {
        return 1;
    }
    0
}

// expect: rejected E0308
pub fn case_type_of_the_item() -> u64 {
    for x in Up(0) {
        return x;
    }
    0
}

// expect: rejected E0277
pub fn case_other_trait_with_the_name() -> u32 {
    trait Iterator {
        fn next(&mut self) -> Option<u32>;
    }
    impl Iterator for Other {
        fn next(&mut self) -> Option<u32> {
            None
        }
    }
    for x in Other(0) {
        return 1;
    }
    0
}
