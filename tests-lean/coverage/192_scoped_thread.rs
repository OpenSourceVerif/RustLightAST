// 192. Concurrency & Async / Thread / Scoped Thread: thread::scope(|s| { s.spawn(|| work()); })

pub fn case_scope() -> i32 {
    let mut a = [1, 2];
    let (x, y) = a.split_at_mut(1);
    std::thread::scope(|s| {
        s.spawn(|| x[0] += 10);
        s.spawn(|| y[0] += 20);
    });
    a[0] * 100 + a[1]
}
