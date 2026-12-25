// 194. Concurrency & Async / Shared State / Lock: Mutex<T>, m.lock().unwrap(), RwLock<T>

use std::sync::{Arc, Mutex, RwLock};

pub fn case_mutex() -> i32 {
    let m = Arc::new(Mutex::new(0));
    let hs: Vec<_> = (0..4)
        .map(|i| {
            let m = m.clone();
            std::thread::spawn(move || *m.lock().unwrap() += i)
        })
        .collect();
    for h in hs {
        h.join().unwrap();
    }
    *m.lock().unwrap()
}

pub fn case_rwlock() -> i32 {
    let l = RwLock::new(5);
    {
        let a = l.read().unwrap();
        let b = l.read().unwrap();
        assert_eq!(*a, *b);
    }
    *l.write().unwrap() += 1;
    *l.read().unwrap()
}
