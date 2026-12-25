// 167. Standard Library / Iterator / For-Loop Desugaring: for x in v is IntoIterator::into_iter(v) with next()

struct Three;

impl IntoIterator for Three {
    type Item = i32;
    type IntoIter = std::array::IntoIter<i32, 3>;
    fn into_iter(self) -> Self::IntoIter {
        [1, 2, 3].into_iter()
    }
}

pub fn case_by_hand() -> i32 {
    let mut it = IntoIterator::into_iter(vec![4, 5]);
    let mut s = 0;
    loop {
        match it.next() {
            Some(x) => s = s * 10 + x,
            None => break,
        }
    }
    s
}

pub fn case_into_iterator() -> i32 {
    let mut s = 0;
    for x in Three {
        s = s * 10 + x;
    }
    s
}
