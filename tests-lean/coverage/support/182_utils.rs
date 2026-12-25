pub fn answer() -> i32 {
    inner::forty() + 2
}

mod inner {
    pub fn forty() -> i32 {
        40
    }
}
