// 131. Traits / Standard Trait / Comparison: PartialEq, Eq, PartialOrd, Ord, Hash

use std::cmp::Ordering;
#[derive(PartialEq, Eq, PartialOrd, Ord, Clone, Copy)]
struct V(i32, i32);

pub fn case_derived() -> bool {
    V(1, 5) < V(2, 0) && V(1, 5) != V(1, 6) && V(3, 3).max(V(3, 4)) == V(3, 4)
}

pub fn case_ordering() -> i32 {
    match 3.cmp(&5) {
        Ordering::Less => 1,
        Ordering::Equal => 2,
        Ordering::Greater => 3,
    }
}
