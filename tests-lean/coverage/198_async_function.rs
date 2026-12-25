// 198. Concurrency & Async / Async / Async Function: async fn fetch() -> u32, async { .. }

use std::{
    future::Future,
    pin::pin,
    task::{Context, Poll, Waker},
};

async fn fetch(x: u32) -> u32 {
    x + 1
}

pub fn case_ready_at_once() -> u32 {
    let f = async { fetch(4).await * 2 };
    let mut f = pin!(f);
    match f.as_mut().poll(&mut Context::from_waker(Waker::noop())) {
        Poll::Ready(x) => x,
        Poll::Pending => 0,
    }
}

pub fn case_nothing_runs_before_poll() -> u32 {
    let _f = async {
        panic!("not polled");
    };
    3
}
