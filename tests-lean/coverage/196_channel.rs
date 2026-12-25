// 196. Concurrency & Async / Message Passing / Channel: let (tx, rx) = mpsc::channel(); tx.send(1); rx.recv()

use std::sync::mpsc;

pub fn case_send_receive() -> i32 {
    let (tx, rx) = mpsc::channel();
    let t2 = tx.clone();
    std::thread::spawn(move || {
        tx.send(1).unwrap();
    })
    .join()
    .unwrap();
    t2.send(2).unwrap();
    drop(t2);
    let a = rx.recv().unwrap() * 10 + rx.recv().unwrap();
    if rx.recv().is_err() { a } else { 0 }
}
