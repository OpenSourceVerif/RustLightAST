// L. Associated constants of types and traits: values, defaults, references that live forever, tables of functions
use std::cell::Cell;
use std::marker::PhantomData;

struct Flags(u8);

impl Flags {
    const READ: u8 = 1;
    const WRITE: u8 = Self::READ << 1;
    pub const BOTH: Flags = Self(Self::READ | Flags::WRITE);
}

pub fn case_inherent() -> u8 {
    Flags::BOTH.0 * 10 + Flags::WRITE
}

trait Id {
    const ID: i32;
    const TWICE: i32 = Self::ID * 2;
    const NAME: &str = "none";
}

impl Id for u8 {
    const ID: i32 = 1;
}

impl Id for u16 {
    const ID: i32 = 2;
    const TWICE: i32 = 5;
    const NAME: &str = "u16";
}

impl<T: Id> Id for Option<T> {
    const ID: i32 = 10 * T::ID;
}

fn id<T: Id>(_: &T) -> i32 {
    T::ID + <T as Id>::TWICE
}

pub fn case_trait() -> (i32, i32, i32, usize) {
    (id(&1u8), id(&2u16), id(&Some(3u16)), u8::NAME.len() + <u16 as Id>::NAME.len())
}

struct Of<T>(PhantomData<T>);

impl<T> Of<T> {
    const SIZE: usize = size_of::<T>();
    const NONE: Option<T> = None;
    const EMPTY: Cell<Option<T>> = Cell::new(None);
}

fn size<T>() -> usize {
    Of::<T>::SIZE
}

pub fn case_generic() -> (usize, usize, bool) {
    (size::<u16>(), Of::<[u64; 3]>::SIZE, Of::<Box<i32>>::NONE.is_none())
}

fn size_ref<T>() -> &'static usize {
    &Of::<T>::SIZE
}

fn none_ref<T>() -> &'static Option<T> {
    &Of::<T>::NONE
}

pub fn case_promoted() -> (usize, bool) {
    (*size_ref::<u32>(), none_ref::<Vec<i32>>().is_none())
}

// Every use is a new value.
pub fn case_each_use() -> (i32, i32) {
    Of::<i32>::EMPTY.set(Some(1));
    let c = Of::<i32>::EMPTY;
    c.set(Some(2));
    (Of::<i32>::EMPTY.get().unwrap_or(0), c.get().unwrap_or(0))
}

pub fn case_with_a_reference() -> i32 {
    let x = 5;
    let c = Of::<&i32>::EMPTY;
    c.set(Some(&x));
    *c.get().unwrap()
}

struct Table {
    drop: unsafe fn(*mut ()),
    size: usize,
}

unsafe fn drop_box<T>(p: *mut ()) {
    unsafe { drop(Box::from_raw(p as *mut T)) }
}

impl<T> Of<T> {
    const TABLE: &'static Table = &Table { drop: drop_box::<T>, size: size_of::<T>() };
    const VALUE: Table = Table { drop: drop_box::<T>, size: size_of::<T>() };
}

struct Erased {
    data: *mut (),
    table: &'static Table,
}

impl Erased {
    fn new<T>(x: T) -> Erased {
        Erased { data: Box::into_raw(Box::new(x)) as *mut (), table: Of::<T>::TABLE }
    }

    fn promoted<T>(x: T) -> Erased {
        Erased { data: Box::into_raw(Box::new(x)) as *mut (), table: &Of::<T>::VALUE }
    }

    fn written<T>(x: T) -> Erased {
        Erased {
            data: Box::into_raw(Box::new(x)) as *mut (),
            table: &Table { drop: drop_box::<T>, size: 2 },
        }
    }
}

impl Drop for Erased {
    fn drop(&mut self) {
        unsafe { (self.table.drop)(self.data) }
    }
}

struct Count<'a>(&'a Cell<i32>);

impl Drop for Count<'_> {
    fn drop(&mut self) {
        self.0.set(self.0.get() + 1)
    }
}

pub fn case_table_of_functions() -> (usize, i32) {
    let n = Cell::new(0);
    let sizes = {
        let a = Erased::new(Count(&n));
        let b = Erased::promoted((Count(&n), Count(&n)));
        let c = Erased::written(7u16);
        a.table.size + b.table.size + c.table.size
    };
    (sizes, n.get())
}

trait Step {
    const STEP: fn(i32) -> i32;
}

impl Step for u8 {
    const STEP: fn(i32) -> i32 = |x| x + 1;
}

fn step<T: Step>(x: i32) -> i32 {
    T::STEP(x) * 100 + (T::STEP)(x) * 10 + <T as Step>::STEP(x)
}

pub fn case_function_in_a_constant() -> i32 {
    step::<u8>(2)
}

struct Buffer {
    bytes: [u8; Buffer::LEN],
}

impl Buffer {
    const HALF: usize = 2;
    const LEN: usize = Self::HALF * 2;

    fn new() -> Buffer {
        Buffer { bytes: [1; Self::LEN] }
    }
}

impl Id for Buffer {
    const ID: i32 = 3;
}

pub fn case_lengths() -> (usize, [i32; 3]) {
    (Buffer::new().bytes.len(), [7; Buffer::ID as usize])
}

pub fn case_repeated() -> usize {
    let mut a: [Option<Box<i32>>; 3] = [Of::<Box<i32>>::NONE; 3];
    a[1] = Some(Box::new(1));
    a.iter().filter(|x| x.is_none()).count()
}

static TOTAL: i32 = <u8 as Id>::ID + Buffer::ID;

pub fn case_in_a_static() -> i32 {
    TOTAL
}

// `<T as Trait>::f` without a call.
trait Area {
    fn area(&self) -> i32;
}

impl Area for i32 {
    fn area(&self) -> i32 {
        *self * *self
    }
}

pub fn case_function_of_a_trait_as_a_value() -> i32 {
    let f = <i32 as Area>::area;
    f(&3) * 100 + [1, 2].iter().map(Area::area).sum::<i32>()
}
