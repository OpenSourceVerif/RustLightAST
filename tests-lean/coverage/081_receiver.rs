// 081. Functions & Methods / Method / Receiver: self, &self, &mut self, self: Box<Self>

struct P(i32);

impl P {
    fn get(&self) -> i32 {
        self.0
    }
    fn set(&mut self, x: i32) {
        self.0 = x;
    }
    fn take(self) -> i32 {
        self.0
    }
    fn unbox(self: Box<Self>) -> i32 {
        self.0
    }
}

pub fn case_receivers() -> i32 {
    let mut p = P(1);
    let a = p.get();
    p.set(2);
    a * 100 + p.take() * 10 + Box::new(P(3)).unbox()
}
