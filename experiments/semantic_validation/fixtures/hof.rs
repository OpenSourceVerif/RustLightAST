use std::rc::Rc;

pub fn make_flag (b: bool) -> Rc<dyn Fn(bool) -> bool> {
    let b_cap = b.clone();
    Rc::new(move |y: bool| -> bool {
        if b_cap.clone() {
            ! y.clone()
        } else {
            y.clone()
        }
    })
}

pub fn apply_twice <A> (f: Rc<dyn Fn(A) -> A>, x: A) -> A
where
    A : Clone + 'static
{
    (*f)((*f)(x.clone()))
}

pub fn twice_flag (b: bool, x: bool) -> bool {
    apply_twice((({
        let b_cap = b.clone();
        Rc::new(move |a: bool| -> bool {
            (*make_flag(b_cap.clone()))(a.clone())
        })
    }) as Rc<dyn Fn(bool) -> bool>), x.clone())
}
