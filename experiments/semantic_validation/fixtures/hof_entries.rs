pub fn case_foldl()->u8 {
    let f=std::rc::Rc::new(move |a:u8,b:u8| a-b) as std::rc::Rc<dyn Fn(u8,u8)->u8>;
    let xs=List::List::Cons(3u8,Box::new(List::List::Cons(5u8,Box::new(List::List::Nil))));
    Highorder_Func_Test::foldl(f,21u8,xs)
}
pub fn case_hof2()->u8 {
    let f=std::rc::Rc::new(move |a:u8,b:u8| a-b) as std::rc::Rc<dyn Fn(u8,u8)->u8>;
    let g=Highorder_Func_Test::hof2(19u8,f);
    (*g)(9u8) + (*g)(16u8)
}
pub fn case_map()->bool {
    let f=std::rc::Rc::new(move |a:bool| !a) as std::rc::Rc<dyn Fn(bool)->bool>;
    let xs=List::List::Cons(true,Box::new(List::List::Nil));
    match Highorder_Func_Test::mapa(f,xs) { List::List::Cons(a,_)=>a, _=>true }
}
pub fn case_nested_alias()->bool {
    let f=std::rc::Rc::new(move |g:std::rc::Rc<dyn Fn(Int::Int)->Int::Int>| g(Int::Int::ZeroInt)) as std::rc::Rc<dyn Fn(std::rc::Rc<dyn Fn(Int::Int)->Int::Int>)->Int::Int>;
    match Highorder_Func_Test::hoft2(f) {Int::Int::Pos(_)=>true, _=>false}
}
pub fn case_curry()->bool {
    let f=Highorder_Func_Test::concat3c(List::List::Nil);
    List::null(f((List::List::Nil,List::List::Nil)))
}
pub fn case_nested_arith()->bool {
    let f=Highorder_Func_Test::hoft0(Int::one_int());
    match (*f)(Int::one_int(),Int::one_int()) { Int::Int::Pos(Arith::Num::Bit1(_))=>true, _=>false }
}
pub fn case_foldr()->u8 {
    let f=std::rc::Rc::new(move |a:u8,b:u8| a+b) as std::rc::Rc<dyn Fn(u8,u8)->u8>;
    let xs=List::List::Cons(11u8,Box::new(List::List::Cons(2u8,Box::new(List::List::Nil))));
    (*Highorder_Func_Test::foldr(f,xs))(5u8)
}
