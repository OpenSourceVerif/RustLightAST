use std::rc::Rc;
#[derive(Clone)]
struct Two<A> { first:A, second:A }
pub fn case_capture_rc() -> u32 {
    let a=Rc::new(Box::new(13u32));
    let b=a.clone();
    let f=Rc::new(move |x:u32| **a+x) as Rc<dyn Fn(u32)->u32>;
    let g=f.clone();
    (*g)(1u32)+(*f)(**b)
}
pub fn case_capture_sharing() -> u8 {
    let x=Rc::new(19u8);
    let f=move |a:u8| *x+a;
    let g=f.clone();
    f(1u8)+g(2u8)
}
pub fn case_capture_box_clone() -> u8 {
    let x=Box::new(19u8);
    let f=move |a:u8| *x+a;
    let g=f.clone();
    f(1u8)+g(2u8)
}
pub fn case_capture_part() -> u8 {
    let x=(Box::new(9u8),Box::new(7u8));
    let f=move |a:u8| *x.0 + a;
    *x.1 + f(3u8)
}
pub fn case_capture_return() -> u8 {
    let f={let x=12u8; move |a:u8| a+x};
    f(3u8)
}
pub fn case_capture_copy_alias() -> u8 {
    let x=3u8;
    let f=move |a:u8| a*x;
    let g=f;
    f(3u8)+g(4u8)
}
pub fn case_capture_mutable() -> u8 {
    let mut x=3u8;
    let mut f=|a:u8| { x+=a; x };
    f(2u8);
    f(4u8);
    x
}
pub fn case_capture_once() -> u8 {
    let x=Box::new(7u8);
    let f=move || x;
    *f()
}
pub fn case_guard_borrow() -> u8 {
    let a=(Box::new(8u8),2u8);
    match &a { (x,y) if **x<*y => *y, (x,_) => **x }
}
pub fn case_borrow_mut() -> u8 {
    let mut x=(2u8,4u8);
    let (a,b)=&mut x;
    *a+=*b;
    x.0
}
pub fn case_ref_field() -> u8 {
    let mut x=Two{first:2u8,second:4u8};
    let y=&mut x;
    y.first+=y.second;
    x.first
}
pub fn case_partial_assign() -> u8 {
    let mut x=(Box::new(7u8),Box::new(3u8));
    let p=x.0;
    x.0=Box::new(8u8);
    *p + *x.0 + *x.1
}
pub fn case_nested_move() -> u8 {
    let x=Box::new(3u8);
    let f=move |a:u8| { let y=x.clone(); move |b:u8| *y+a+b };
    f(1u8)(2u8)+f(2u8)(1u8)
}
pub fn case_capture_implicit_move() -> u8 {
    let f={ let x=Box::new(8u8); || x };
    *f()
}
pub fn case_capture_implicit_mut() -> u8 {
    let mut total=4u8;
    let mut f=|a:u8| { total+=a; };
    f(2u8);
    f(6u8);
    total
}
pub fn case_disjoint() -> u32 {
    let p=Two{ first:Box::new(22u32), second:Box::new(13u32) };
    let f=move |x:u32| *p.first-x;
    let g=move |x:u32| *p.second+x;
    f(g(2u32))
}
