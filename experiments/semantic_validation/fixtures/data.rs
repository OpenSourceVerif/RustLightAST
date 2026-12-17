#[derive(Clone)]
enum S<A> { Pair(A,A), Empty }
struct P<A> { left: A, right: A }
type T<A> = (A,A);
fn test(x:S<bool>)->bool { match x { S::Pair(a,b)=>a && b, S::Empty=>false } }
pub fn case_generic_ctor()->bool { test(S::Pair(true,false)) }
pub fn case_generic_unit()->bool { test(S::<bool>::Empty) }
pub fn case_struct()->bool { let p=P{left:true,right:false}; p.left && !p.right }
pub fn case_struct_pat()->bool { let P{left:x,right:y}=P{left:false,right:true}; x || y }
fn proj<A>(x:T<A>)->A { x.0 }
pub fn case_alias_type()->bool { proj((false,true)) }
fn get(x:&S<bool>)->bool { match x { S::Pair(a,b)=>*a && *b, S::Empty=>false } }
pub fn case_ref_pat()->bool { get(&S::Pair(true,true)) }
pub fn case_ref_tuple()->u8 { let x=(3u8,4u8); match &x { (a,b)=>*a + *b } }
pub fn case_ref_mixed()->bool { let x=S::Pair(false,true); match (&x,true) { (S::Pair(a,b),c)=>*a || *b && c, _=>false } }
trait Select { fn pick<X>(a:X,b:X)->X; }
impl Select for bool { fn pick<X>(a:X,b:X)->X { b } }
pub fn case_method_params()->u8 { <bool as Select>::pick::<u8>(7u8,9u8) }
pub fn case_method_infer()->u8 { <bool as Select>::pick(9u8,11u8) }
trait P0 { fn test(a:Self)->bool where Self:Sized; }
trait P1:P0 {}
impl P0 for bool { fn test(a:bool)->bool { !a } }
impl<X:P0> P1 for X {}
fn use_super<A:P1>(a:A)->bool { <A as P0>::test(a) }
pub fn case_blanket()->bool { use_super(false) }
const FLAG:bool=true;
pub fn case_const()->bool { FLAG }
