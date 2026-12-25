// I. two-phase borrows: the receiver is only borrowed mutably at the call

struct P {
    n: i32,
}

impl P {
    fn get(&self) -> i32 {
        self.n
    }
    fn add(&mut self, x: i32) {
        self.n += x;
    }
}

pub fn case_argument_reads_the_receiver() -> i32 {
    let mut p: P = P { n: 5 };
    p.add(p.get());
    p.add(p.n);
    p.n
}
