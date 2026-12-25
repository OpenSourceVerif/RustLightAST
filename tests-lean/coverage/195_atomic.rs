// 195. Concurrency & Async / Shared State / Atomic: AtomicUsize, a.fetch_add(1, Ordering::SeqCst)

use std::sync::atomic::{AtomicUsize, Ordering};

pub fn case_fetch_add() -> usize {
    let a = AtomicUsize::new(3);
    std::thread::scope(|s| {
        for _ in 0..4 {
            s.spawn(|| a.fetch_add(1, Ordering::SeqCst));
        }
    });
    a.load(Ordering::SeqCst)
}
