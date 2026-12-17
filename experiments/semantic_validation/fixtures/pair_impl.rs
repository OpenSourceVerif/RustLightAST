pub mod HOL {
pub trait Equal {
    fn equal (x0: Self, x1: Self) -> bool where Self: Sized;
}

pub fn eq <A> (a: A, b: A) -> bool
where
    A : Clone + Equal + 'static
{
    <A as Equal>::equal(a.clone(), b.clone())
}

pub fn undefined<A>() -> A
where
    A : Clone + 'static
{
    panic!("HOL.undefined")
}
}
use crate::HOL::Equal;
use crate::HOL::eq;

impl <A : Clone + Equal + 'static,  B : Clone + Equal + 'static> Equal for
    (A, B) {
    fn equal (x0: (A, B), x1: (A, B)) -> bool {
        match (x0, x1) {
            ((x1, x2), (y1, y2)) => eq(x1.clone(), y1.clone()) &&
                                      eq(x2.clone(), y2.clone()),
            _ => panic!("non-exhaustive match")
        }
    }
}

