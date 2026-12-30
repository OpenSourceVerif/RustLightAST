#[derive(Clone)]
pub enum FlagPair {
    PairOfBits(bool, bool),
}

#[derive(Clone)]
pub enum Trail<A> {
    Tip,
    Extend(A, Box<Trail<A>>),
    Join(Box<Trail<A>>, Box<Trail<A>>),
}
