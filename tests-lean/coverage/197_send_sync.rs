// 197. Concurrency & Async / Marker Trait / Send & Sync: T: Send + 'static for thread::spawn

fn run<T: Send + 'static>(x: T, f: fn(T) -> i32) -> i32 {
    std::thread::spawn(move || f(x)).join().unwrap()
}

pub fn case_send() -> i32 {
    run(Box::new(4), |b| *b + 1)
}
