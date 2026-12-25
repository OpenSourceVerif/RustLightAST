// 200. Concurrency & Async / Async / Executor: tokio, async-std (outside std)

use std::{
    collections::VecDeque,
    future::Future,
    pin::Pin,
    sync::{Arc, Mutex},
    task::{Context, Poll, Waker},
};
struct Yield(bool);

impl Future for Yield {
    type Output = ();
    fn poll(mut self: Pin<&mut Self>, cx: &mut Context) -> Poll<()> {
        if self.0 {
            Poll::Ready(())
        } else {
            self.0 = true;
            cx.waker().wake_by_ref();
            Poll::Pending
        }
    }
}

async fn task(id: u32, log: Arc<Mutex<u32>>) {
    for _ in 0..2 {
        {
            let mut l = log.lock().unwrap();
            *l = *l * 10 + id;
        }
        Yield(false).await;
    }
}

pub fn case_two_tasks() -> u32 {
    let log = Arc::new(Mutex::new(0));
    let mut queue: VecDeque<Pin<Box<dyn Future<Output = ()>>>> = VecDeque::new();
    queue.push_back(Box::pin(task(1, log.clone())));
    queue.push_back(Box::pin(task(2, log.clone())));
    let mut cx = Context::from_waker(Waker::noop());
    while let Some(mut t) = queue.pop_front() {
        if t.as_mut().poll(&mut cx).is_pending() {
            queue.push_back(t);
        }
    }
    *log.lock().unwrap()
}
