// E. ManuallyDrop

use std::mem::ManuallyDrop;

static mut DROPPED: i32 = 0;

struct D(i32);

impl Drop for D {
    fn drop(&mut self) {
        unsafe {
            DROPPED = DROPPED * 10 + self.0;
        }
    }
}

fn dropped() -> i32 {
    unsafe {
        let n: i32 = DROPPED;
        DROPPED = 0;
        n
    }
}

pub fn case_not_dropped() -> i32 {
    {
        let m: ManuallyDrop<D> = ManuallyDrop::new(D(1));
        let _d: D = D(m.0 + 1);
    }
    dropped()
}

pub fn case_dropped_by_hand() -> i32 {
    {
        let mut m: ManuallyDrop<D> = ManuallyDrop::new(D(1));
        let _d: D = D(2);
        unsafe {
            ManuallyDrop::drop(&mut m);
        }
    }
    dropped()
}

pub fn case_into_inner() -> i32 {
    {
        let m: ManuallyDrop<D> = ManuallyDrop::new(D(3));
        let _d: D = ManuallyDrop::into_inner(m);
        let _e: D = D(4);
    }
    dropped()
}
