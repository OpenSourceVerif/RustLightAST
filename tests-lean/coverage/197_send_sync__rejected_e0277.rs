// 197. Concurrency & Async / Marker Trait / Send & Sync: T: Send + 'static for thread::spawn
// expect: rejected E0277

pub fn case_rc_is_not_send() -> i32 {
    let r = std::rc::Rc::new(4);
    std::thread::spawn(move || *r).join().unwrap()
}
