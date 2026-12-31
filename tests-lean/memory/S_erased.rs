// S. values behind pointers that do not know their type, without function pointers

struct Callback<'a> {
    data: *mut (),
    call: &'a dyn Fn(*mut (), i32) -> i32,
}

fn run(c: &Callback, n: i32) -> i32 {
    let mut last: i32 = 0;
    for i in 1..n + 1 {
        last = (c.call)(c.data, i);
    }
    last
}

pub fn case_callback() -> i32 {
    let add = |p: *mut (), x: i32| {
        let sum: &mut i32 = unsafe { &mut *(p as *mut i32) };
        *sum += x;
        *sum
    };
    let push = |p: *mut (), x: i32| {
        let v: &mut Vec<i32> = unsafe { &mut *(p as *mut Vec<i32>) };
        v.push(x);
        v.len() as i32
    };
    let mut sum: i32 = 10;
    let mut v: Vec<i32> = Vec::new();
    let a: Callback = Callback {
        data: &raw mut sum as *mut (),
        call: &add,
    };
    let b: Callback = Callback {
        data: &raw mut v as *mut (),
        call: &push,
    };
    let x: i32 = run(&a, 4);
    let y: i32 = run(&b, 3);
    x * 1000 + y * 100 + sum + v[2]
}

// The number says what is behind the pointer.
struct Any {
    kind: u8,
    p: *mut (),
}

fn show(a: &Any) -> i32 {
    unsafe {
        match a.kind {
            0 => *(a.p as *const i32),
            1 => (*(a.p as *const Vec<i32>)).len() as i32,
            _ => **(a.p as *const Box<i32>),
        }
    }
}

fn free(a: Any) {
    unsafe {
        match a.kind {
            0 => drop(Box::from_raw(a.p as *mut i32)),
            1 => drop(Box::from_raw(a.p as *mut Vec<i32>)),
            _ => drop(Box::from_raw(a.p as *mut Box<i32>)),
        }
    }
}

pub fn case_kind_beside_the_pointer() -> i32 {
    let a: Any = Any {
        kind: 0,
        p: Box::into_raw(Box::new(7)) as *mut (),
    };
    let b: Any = Any {
        kind: 1,
        p: Box::into_raw(Box::new(vec![1, 2, 3])) as *mut (),
    };
    let c: Any = Any {
        kind: 2,
        p: Box::into_raw(Box::new(Box::new(5))) as *mut (),
    };
    let n: i32 = show(&a) * 100 + show(&b) * 10 + show(&c);
    free(a);
    free(b);
    free(c);
    n
}
