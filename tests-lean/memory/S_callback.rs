// S. callbacks in the way of C: a function, and a pointer to its data

struct Callback {
    data: *mut (),
    call: unsafe fn(*mut (), i32) -> i32,
}

unsafe fn add(data: *mut (), x: i32) -> i32 {
    let sum: &mut i32 = unsafe { &mut *(data as *mut i32) };
    *sum += x;
    *sum
}

unsafe fn push(data: *mut (), x: i32) -> i32 {
    let v: &mut Vec<i32> = unsafe { &mut *(data as *mut Vec<i32>) };
    v.push(x);
    v.len() as i32
}

fn run(c: &Callback, n: i32) -> i32 {
    let mut last: i32 = 0;
    for i in 1..n + 1 {
        last = unsafe { (c.call)(c.data, i) };
    }
    last
}

pub fn case_data_behind_a_unit_pointer() -> i32 {
    let mut sum: i32 = 10;
    let mut v: Vec<i32> = Vec::new();
    let a: Callback = Callback {
        data: &raw mut sum as *mut (),
        call: add,
    };
    let b: Callback = Callback {
        data: &raw mut v as *mut (),
        call: push,
    };
    let x: i32 = run(&a, 4);
    let y: i32 = run(&b, 3);
    x * 1000 + y * 100 + sum + v[2]
}

// A closure of any type, called through a function made for its type
unsafe fn call_closure<F: FnMut(i32) -> i32>(data: *mut (), x: i32) -> i32 {
    let f: &mut F = unsafe { &mut *(data as *mut F) };
    f(x)
}

fn callback<F: FnMut(i32) -> i32>(f: &mut F) -> Callback {
    Callback {
        data: f as *mut F as *mut (),
        call: call_closure::<F>,
    }
}

pub fn case_closure_behind_a_unit_pointer() -> i32 {
    let mut n: i32 = 0;
    let mut f = |x: i32| {
        n = n * 10 + x;
        n
    };
    let c: Callback = callback(&mut f);
    run(&c, 3);
    run(&c, 2)
}

// An owner of a value whose type is forgotten: only its drop is left.
struct Erased {
    p: *mut u8,
    free: unsafe fn(*mut u8),
}

unsafe fn free<T>(p: *mut u8) {
    unsafe {
        drop(Box::from_raw(p as *mut T));
    }
}

fn erase<T>(x: T) -> Erased {
    Erased {
        p: Box::into_raw(Box::new(x)) as *mut u8,
        free: free::<T>,
    }
}

impl Drop for Erased {
    fn drop(&mut self) {
        unsafe {
            (self.free)(self.p);
        }
    }
}

pub fn case_erased_owner() -> usize {
    let r: std::rc::Rc<i32> = std::rc::Rc::new(1);
    let all: [Erased; 3] = [
        erase(r.clone()),
        erase((5u8, r.clone())),
        erase(vec![r.clone(), r.clone()]),
    ];
    let n: usize = std::rc::Rc::strong_count(&r);
    drop(all);
    n * 10 + std::rc::Rc::strong_count(&r)
}

// The functions of a trait object, as a table made by hand
struct Table {
    area: unsafe fn(*const u8) -> i32,
    grow: unsafe fn(*mut u8, i32),
}

struct Square(i32);

struct Rectangle {
    w: i32,
    h: i32,
}

unsafe fn square_area(p: *const u8) -> i32 {
    let s: &Square = unsafe { &*(p as *const Square) };
    s.0 * s.0
}

unsafe fn square_grow(p: *mut u8, n: i32) {
    unsafe {
        (*(p as *mut Square)).0 += n;
    }
}

unsafe fn rectangle_area(p: *const u8) -> i32 {
    let r: &Rectangle = unsafe { &*(p as *const Rectangle) };
    r.w * r.h
}

unsafe fn rectangle_grow(p: *mut u8, n: i32) {
    unsafe {
        (*(p as *mut Rectangle)).w += n;
    }
}

static SQUARE: Table = Table {
    area: square_area,
    grow: square_grow,
};
static RECTANGLE: Table = Table {
    area: rectangle_area,
    grow: rectangle_grow,
};

pub fn case_table_of_functions() -> i32 {
    let mut s: Square = Square(3);
    let mut r: Rectangle = Rectangle { w: 2, h: 5 };
    let shapes: [(*mut u8, &Table); 2] = [
        (&raw mut s as *mut u8, &SQUARE),
        (&raw mut r as *mut u8, &RECTANGLE),
    ];
    let mut n: i32 = 0;
    for i in 0..2 {
        let (p, table): (*mut u8, &Table) = shapes[i];
        unsafe {
            (table.grow)(p, 1);
            n = n * 100 + (table.area)(p);
        }
    }
    n
}
