// 199. Concurrency & Async / Async / Await & Future: fetch().await, impl Future<Output = u32>

use std::{
    future::Future,
    pin::{Pin, pin},
    task::{Context, Poll, Waker},
};
struct Later(u32);

impl Future for Later {
    type Output = u32;
    fn poll(mut self: Pin<&mut Self>, _cx: &mut Context) -> Poll<u32> {
        if self.0 == 0 {
            Poll::Ready(7)
        } else {
            self.0 -= 1;
            Poll::Pending
        }
    }
}

fn both() -> impl Future<Output = u32> {
    async { Later(2).await + Later(1).await }
}

pub fn case_polls() -> u32 {
    let mut f = pin!(both());
    let mut n = 0;
    loop {
        n += 1;
        if let Poll::Ready(x) = f.as_mut().poll(&mut Context::from_waker(Waker::noop())) {
            return n * 100 + x;
        }
    }
}
