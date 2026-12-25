// 166. Standard Library / Iterator / Iterator Trait: trait Iterator { type Item; fn next(&mut self) -> Option<Self::Item>; }

struct Down(i32);

impl Iterator for Down {
    type Item = i32;
    fn next(&mut self) -> Option<i32> {
        if self.0 == 0 {
            None
        } else {
            self.0 -= 1;
            Some(self.0)
        }
    }
}

pub fn case_next() -> i32 {
    let mut d = Down(2);
    d.next().unwrap() * 10 + d.next().unwrap() + d.next().is_none() as i32 * 100
}

pub fn case_for() -> i32 {
    let mut s = 0;
    for x in Down(4) {
        s = s * 10 + x;
    }
    s
}
