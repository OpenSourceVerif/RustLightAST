// G. order in which the parts of a value are dropped

static mut LOG: i32 = 0;

// Dropping D(n) writes the digit n.
struct D(i32);

impl Drop for D {
    fn drop(&mut self) {
        log(self.0);
    }
}

fn log(n: i32) {
    unsafe {
        LOG = LOG * 10 + n;
    }
}

// What was dropped so far, and starts again.
fn dropped() -> i32 {
    unsafe {
        let n: i32 = LOG;
        LOG = 0;
        n
    }
}

struct Pair {
    a: D,
    b: D,
}

struct Outer {
    n: i32,
    p: Pair,
    d: D,
}

impl Drop for Outer {
    fn drop(&mut self) {
        log(self.n);
    }
}

// The order of the declaration counts.
pub fn case_fields_written_in_another_order() -> i32 {
    {
        let _p: Pair = Pair { b: D(2), a: D(1) };
    }
    dropped()
}

pub fn case_tuple_and_array() -> i32 {
    {
        let _t: (D, D) = (D(1), D(2));
        let _a: [D; 2] = [D(3), D(4)];
    }
    dropped()
}

pub fn case_struct_before_its_fields() -> i32 {
    {
        let _o: Outer = Outer {
            n: 5,
            p: Pair { a: D(1), b: D(2) },
            d: D(3),
        };
    }
    dropped()
}
