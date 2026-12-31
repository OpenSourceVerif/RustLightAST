// Only included in the single-call native test executable.
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicIsize, Ordering::Relaxed};
struct Measure;
static LIVE: AtomicIsize = AtomicIsize::new(0);
static BYTES: AtomicIsize = AtomicIsize::new(0);
static ALLOCS: AtomicIsize = AtomicIsize::new(0);
// SAFETY: forward each request and its exact pointer/layout to System.
// No allocation or unwinding is performed by the counters.
unsafe impl GlobalAlloc for Measure {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let p = unsafe { System.alloc(layout) };
        if !p.is_null() {
            LIVE.fetch_add(1, Relaxed);
            BYTES.fetch_add(layout.size() as isize, Relaxed);
            ALLOCS.fetch_add(1, Relaxed);
        }
        p
    }
    unsafe fn dealloc(&self, p: *mut u8, layout: Layout) {
        unsafe { System.dealloc(p, layout) };
        LIVE.fetch_sub(1, Relaxed);
        BYTES.fetch_sub(layout.size() as isize, Relaxed);
    }
}
#[global_allocator]
static OBSERVER: Measure = Measure;
fn rl45_report<T: std::fmt::Display>(f: fn() -> T) {
    drop(std::panic::catch_unwind(|| panic!("warm-up")));
    let a = LIVE.load(Relaxed);
    let b = BYTES.load(Relaxed);
    let count = ALLOCS.load(Relaxed);
    let result = std::panic::catch_unwind(f);
    let panicked = result.is_err();
    drop(result);
    let end = LIVE.load(Relaxed);
    let endb = BYTES.load(Relaxed);
    let n = ALLOCS.load(Relaxed);
    println!(
        "{} {} {} {}",
        if panicked { "panic" } else { "returned" },
        end - a,
        endb - b,
        n - count
    );
}
