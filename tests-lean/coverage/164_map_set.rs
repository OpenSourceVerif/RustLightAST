// 164. Standard Library / Collection / Map & Set: HashMap<K, V>, HashSet<T>, BTreeMap<K, V>

use std::collections::{BTreeMap, HashMap, HashSet};

pub fn case_hash_map() -> i32 {
    let mut m = HashMap::new();
    m.insert(1, 10);
    m.insert(2, 20);
    *m.entry(1).or_insert(0) += 5;
    m[&1] + m.len() as i32
}

pub fn case_hash_set() -> usize {
    let s: HashSet<i32> = [1, 2, 2, 3].into_iter().collect();
    s.len()
}

pub fn case_btree_map() -> i32 {
    let mut m = BTreeMap::new();
    m.insert(3, 1);
    m.insert(1, 2);
    let mut s = 0;
    for (k, v) in &m {
        s = s * 100 + k * 10 + v;
    }
    s
}
