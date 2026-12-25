// 165. Standard Library / Collection / Other Collection: VecDeque<T>, BinaryHeap<T>, LinkedList<T>

use std::collections::{BinaryHeap, LinkedList, VecDeque};

pub fn case_deque() -> i32 {
    let mut d = VecDeque::new();
    d.push_back(1);
    d.push_back(2);
    d.push_front(3);
    d.pop_front().unwrap() * 10 + d.pop_back().unwrap()
}

pub fn case_heap() -> i32 {
    let mut h = BinaryHeap::from([3, 9, 4]);
    h.pop().unwrap() * 10 + h.pop().unwrap()
}

pub fn case_linked_list() -> usize {
    let mut l = LinkedList::new();
    l.push_back(1);
    l.push_back(2);
    l.len()
}
