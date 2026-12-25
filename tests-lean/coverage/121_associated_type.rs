// 121. Traits / Definition / Associated Type & Constant: trait Iterator { type Item; }, const ID: u32;

trait Source {
    type Item;
    const ID: u32;
    fn next(&mut self) -> Self::Item;
}

struct Count(u32);

impl Source for Count {
    type Item = u32;
    const ID: u32 = 7;
    fn next(&mut self) -> u32 {
        self.0 += 1;
        self.0
    }
}

fn two<S: Source<Item = u32>>(s: &mut S) -> u32 {
    s.next() * 10 + s.next() + S::ID * 100
}

pub fn case_both() -> u32 {
    two(&mut Count(3))
}
