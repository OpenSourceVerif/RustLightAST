// 162. Standard Library / Collection / Vec<T>: Vec::new(), vec![1, 2], v.push(x), v.pop(), v.len(), v[i], v.truncate(n)

pub fn case_push_pop() -> i32 {
    let mut v = Vec::new();
    v.push(1);
    v.push(2);
    v.push(3);
    let a = v.pop().unwrap();
    v[0] = 9;
    a * 100 + v[0] * 10 + v.len() as i32
}

pub fn case_macro_truncate() -> usize {
    let mut v = vec![1, 2, 3, 4];
    v.truncate(2);
    v.len()
}

pub fn case_out_of_bounds() -> i32 {
    let v = vec![1, 2];
    let i = 2;
    v[i]
}
