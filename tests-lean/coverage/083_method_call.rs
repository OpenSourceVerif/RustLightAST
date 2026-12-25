// 083. Functions & Methods / Method / Method Call: p.norm(), v.len(); auto-ref and auto-deref: p.norm() for (&p).norm()

struct P(i32);

impl P {
    fn get(&self) -> i32 {
        self.0
    }
    fn bump(&mut self) -> &mut P {
        self.0 += 1;
        self
    }
}

pub fn case_auto_ref() -> i32 {
    let mut p = P(1);
    p.bump().bump();
    p.get()
}

pub fn case_auto_deref() -> i32 {
    let b = Box::new(P(4));
    let r = &&b;
    r.get()
}
