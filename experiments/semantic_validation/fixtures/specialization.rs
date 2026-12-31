// In generic code the receiver type and bounds at the definition site
// determine what is cloned. Even if A becomes bool, this clones the reference.
fn ref_copy<A>(x: &A) -> &A { x.clone() }
fn value_copy<A: Clone>(x: A) -> A { x.clone() }
fn deref_copy<A: Clone>(x: &A) -> A { x.clone() }

trait Pass: Sized {
    fn through(x: &Self) -> &Self;
    fn pair<B: Clone>(x: Self, b: B) -> (Self, B);
}

impl<A> Pass for A {
    fn through(x: &Self) -> &Self { x.clone() }
    fn pair<B: Clone>(x: Self, b: B) -> (Self, B) {
        let result: (Self, B);
        result = (x, b.clone());
        result
    }
}

trait Read: Sized { fn read(x: Self) -> bool; }
trait Parent where Self: Read + Clone {}
impl Read for bool { fn read(x: Self) -> bool { x } }
impl Parent for bool {}

fn inherited<T: Parent>(x: T) -> bool { <T as Read>::read(x.clone()) }

pub fn case_reference_clone() -> bool {
    let b = true;
    *ref_copy(&b) && *value_copy(&b) && deref_copy(&b)
}

pub fn case_impl_clone() -> bool {
    let b = true;
    *<bool as Pass>::through(&b)
}

pub fn case_method_let() -> bool {
    let t = <Box<bool> as Pass>::pair::<Box<bool>>(Box::new(true), Box::new(false));
    *t.0 && !*t.1
}

pub fn case_where_super() -> bool { inherited(true) }

pub fn case_generic_local() -> bool {
    fn inner<T>(x: &T) -> &T { x.clone() }
    let a = true;
    *inner(&a)
}

pub fn case_structural_equality() -> bool {
    let p = ([true, false], ());
    p == ([true, false], ()) && p != ([false, true], ())
}

fn store(i: usize) -> bool {
    let mut a = [Box::new(false)];
    a[i] = Box::new(true);
    *a[0]
}

pub fn case_assignment_panic() -> bool { store(3usize) }
pub fn case_assignment_normal() -> bool { store(0usize) }
