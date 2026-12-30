
pub fn check_comp(v: bool, constant: bool) -> (bool, bool) {
    let f = Rc::new(move |x: bool| { !x }) as Rc<dyn Fn(bool) -> bool>;
    let g = Rc::new(move |x: bool| { constant || x }) as Rc<dyn Fn(bool) -> bool>;
    let h = comp::<bool, bool, bool>(f, g);
    ((*h)(v), (*h)(!v))
}
