// 191. Concurrency & Async / Thread / Spawn & Join: let h = thread::spawn(move || work()); h.join()

use std::thread;

pub fn case_join() -> i32 {
    let x = 5;
    let h = thread::spawn(move || x * 2);
    h.join().unwrap() + x
}

pub fn case_panic_in_thread() -> bool {
    let h = thread::spawn(|| panic!("in thread"));
    let r: Result<(), _> = h.join();
    r.is_err()
}
