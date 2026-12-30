theory TV_Specialization_Test
  imports RustLight_Semantics.RL_Validation
begin

definition closed_example where
  "closed_example src = validate_closed 256 [([],map (integer_of_nat \<circ> of_char) src)]
     [map (integer_of_nat \<circ> of_char) ''test'']"

text \<open>A call with T = bool must not change the operation selected for
  an unconstrained reference in the generic definition. The same property
  matters for nested items, method parameters and generic impl heads.\<close>

lemma specialize_examples:
  "list_all (\<lambda>src. closed_example src = Some [(1,1,True)]) [
     ''fn same<A>(x:&A)->&A { x.clone() } fn test()->bool { let b=true; *same(&b) }'',
     ''fn same<A:Clone>(x:A)->A { x.clone() } fn test()->bool { let b=true; *same(&b) }'',
     ''fn foo<T:Clone>(x:&T)->T { x.clone() } fn test()->bool { let b=true; foo(&b) }'',
     ''fn test()->bool{fn same<A>(x:&A)->&A{x.clone()} let b=true; *same(&b)}'',
     ''trait S:Sized { fn same(x:&Self)->&Self; } impl<A> S for A {fn same(x:&Self)->&Self { x.clone() }} fn test()->bool {let b=true; *<bool as S>::same(&b)}'',
     ''trait F:Sized { fn f<T>(x:&T)->&T; } impl F for bool { fn f<T>(x:&T)->&T{x.clone()} } fn test()->bool{ let b=true; *<bool as F>::f::<bool>(&b)}'',
     ''fn outer<A>(x:A)->A {fn g<A:Clone>(x:A)->A{x.clone()} let z=g(1u8); x} fn test()->bool{ outer(true) }'',
     ''trait Relay: Sized { fn pass<T: Clone>(x: Self, y:T) -> (Self,T); } impl Relay for bool { fn pass<T: Clone>(x: Self,y:T) -> (Self,T) { let a: (Self,T); a=(x,y.clone()); a } } fn test()->bool { <bool as Relay>::pass(true,true).1 }'',
     ''trait Relay: Sized {fn get(x:Self)->Self;} impl Relay for bool {fn get(x:Self)->Self { let f=move |y:Self| {let z:Self; z=y; z}; f(x) }} fn test()->bool{<bool as Relay>::get(true)}'',
     ''trait P: Sized { fn val(x: Self)->bool; } trait Q: Sized where Self: P {} impl P for bool {fn val(x:Self)->bool{x}} impl Q for bool {} fn g<A: Q>(x:A)->bool { <A as P>::val(x) } fn test()->bool {g(true)}'',
     ''trait Q: Sized where Self: Clone {} impl Q for bool {} fn g<A: Q>(x:A)->A { x.clone() } fn test()->bool {g(true)}'',
     ''fn test()->bool{ let a = ([true,false],()); a == ([true,false],()) && a != ([false,true],()) }'']"
  by eval

text \<open>Neither a concrete coincidence nor a template assumption can
  discharge a missing bound. References and boxes do not get pointer equality.\<close>
lemma specialization_negatives:
  "list_all (\<lambda>src. closed_example src = Some [(18,0,False)]) [
     ''fn bad<A>(x:A)->A{x.clone()} fn test()->bool{bad(true)}'',
     ''trait P:Sized { fn id(x:Self)->Self; } fn g<A:P>(x:A)->A{<A as P>::id(x)} fn test()->bool{g(true)}'',
     ''fn test()->bool{(Box::new(true),) == (Box::new(true),)}'']"
  by eval

text \<open>Failure between evaluating the RHS and obtaining its destination
  must release the pending owner, but a successful store consumes it.\<close>
lemma pending_assignment_tests:
  "list_all (\<lambda>src. closed_example src = Some [(0,0,True)]) [
     ''fn set(i:usize)->bool { let mut a = [Box::new(false)]; a[i] = Box::new(true); *a[0] } fn test()->bool { set(3usize) }'',
     ''fn bad()->usize { panic!() } fn test()->bool { let mut a = [Box::new(false)]; a[bad()] = Box::new(true); *a[0] }''] \<and>
   closed_example ''fn test()->bool {let mut x=Box::new(false); x=Box::new(true); *x}'' = Some [(1,1,True)]"
  by eval

end
