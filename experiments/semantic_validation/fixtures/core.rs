use std::rc::Rc;
fn id<A>(x: A) -> A { x }
fn neg(x: bool) -> bool { !x }
fn pick<A:Clone>(x: A, b: bool) -> A { if b { x.clone() } else { x } }
pub fn case_explicit() -> bool { id::<bool>(true) }
pub fn case_implicit() -> bool { id(false) }
pub fn case_alias() -> bool { let f = neg; f(false) && !f(true) }
pub fn case_alias_generic() -> u32 { let f = id::<u32>; f(601u32) }
pub fn case_shadow() -> bool { let a = true; let f = move |b:bool| a && b; let a = false; f(!a) }
pub fn case_byref() -> bool { let a = true; let f = |b:bool| a && b; f(false) || f(true) }
pub fn case_move() -> u8 { let x = Box::new(9u8); let f = move |b:u8| *x + b; f(2u8)+f(4u8) }
pub fn case_closure_implicit() -> bool { let f = |x| x; f(true) }
pub fn case_copy() -> u8 { let x = 5u8; let f = move |y:u8| x+y; f(x) }
pub fn case_order() -> u32 { let a=10u32; let b=2u32; let f=move |x:u32| a - b + x; f(3u32) }
pub fn case_generic_box() -> u8 { *pick(Box::new(29u8),true) }
fn make(x: Box<u32>) -> Rc<dyn Fn(u32) -> u32> { Rc::new(move |y:u32| *x + y) }
pub fn case_dynamic() -> u32 { let f=make(Box::new(5u32)); let g=f.clone(); (*f)(7u32) + g(9u32) }
fn twice<A:Clone>(f:Rc<dyn Fn(A)->A>, x:A) -> A { (*f)((*f)(x)) }
pub fn case_dynamic_cast() -> bool { twice(Rc::new(move |a:bool| !a) as Rc<dyn Fn(bool)->bool>,false) }
pub fn case_zero() -> bool { let f=move || true; f() }
pub fn case_nested() -> bool { let f=move |x:bool| move |y:bool| x && y; f(true)(true) }
pub fn case_closure_panic() -> bool { let f=move |x:bool| if x { panic!("x") } else { x }; f(true) }
pub fn case_static_fn() -> bool { let f=Rc::new(neg) as Rc<dyn Fn(bool)->bool>; f(true) }
pub fn case_box_fn() -> bool { let f=Box::new(move |a:bool| !a) as Box<dyn Fn(bool)->bool>; f(false) }
