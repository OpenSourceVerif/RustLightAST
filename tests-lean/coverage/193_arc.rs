// 193. Concurrency & Async / Shared State / Arc<T>: Arc::new(x), Arc::clone(&a)

use std::sync::Arc;

pub fn case_shared() -> i32 {
    let a = Arc::new(5);
    let b = Arc::clone(&a);
    let h = std::thread::spawn(move || *b + 1);
    h.join().unwrap() * 10 + Arc::strong_count(&a) as i32
}
