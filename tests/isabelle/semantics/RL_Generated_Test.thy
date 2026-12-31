theory RL_Generated_Test
  imports "RustLight_Semantics.RL_Validation"
begin

rust_import generated = "../../fixtures/generated.rs"

definition sample :: "crate \<Rightarrow> string \<Rightarrow> integer \<times> integer \<times> bool" where
  "sample c name = observe_call 256 (build_genv c) (map (integer_of_nat \<circ> of_char) name)"

text \<open>The last component checks that every stack slot and heap cell
  is dead after the scalar result has crossed the call boundary.\<close>
lemma generated_entries:
  "map (sample generated) [''witnesses'',''shared'',''reborrow'',''nested''] =
    replicate 4 (1,1,True)"
  by eval

definition sample_text where
  "sample_text src = map_option (\<lambda>c. sample c ''test'') (parse_crate [([],source_bytes src)])"

lemma rejected_instances:
  "sample_text ''fn test()->bool { fn g<T: Copy>(x:T)->bool{true} g(Box::new(true)) }'' = Some (18,0,False) \<and>
   sample_text ''fn test()->bool { fn g(x:bool)->bool{()} g(true) }'' = Some (18,0,False) \<and>
   sample_text ''fn test()->bool { fn g<T>(x:T)->bool{x} g(1u8) }'' = Some (18,0,False) \<and>
   sample_text ''fn test()->bool { fn g<T>(x:T)->bool{x} g(true) }'' = Some (18,0,False) \<and>
   sample_text ''fn test()->bool { fn g<T>(x:T)->T{x.clone()} g(true) }'' = Some (18,0,False) \<and>
   sample_text ''fn test()->bool { fn g<A,B>(x:A,y:B)->A{y} g(true,false) }'' = Some (18,0,False) \<and>
   sample_text ''fn test()->bool { let x = true; fn g()->bool{x} g() }'' = Some (18,0,False) \<and>
   sample_text ''fn test()->bool { let x = true; let r = &x; fn g(x:&mut bool)->bool{*x} g(r) }'' = Some (18,0,False)"
  by eval

text \<open>Definition checking does not need a concrete implementation.
  Removing either bound makes this body ill-typed. A valid declaration
  alone cannot justify an invocation at bool.\<close>
definition definitions_of where
  "definitions_of src = map_option (check_definitions \<circ> build_genv) (parse_crate [([],source_bytes src)])"

lemma rigid_definition_tests:
  "definitions_of ''trait P { fn p(x:Self)->bool where Self:Sized; } fn g<T: Clone + P>(x:T)->bool{ <T as P>::p(x.clone()) }'' = Some True \<and>
   definitions_of ''trait P { fn p(x:Self)->bool where Self:Sized; } fn g<T: P>(x:T)->bool{ <T as P>::p(x.clone()) }'' = Some False \<and>
   definitions_of ''trait P { fn p(x:Self)->bool where Self:Sized; } fn g<T: Clone>(x:T)->bool{ <T as P>::p(x.clone()) }'' = Some False \<and>
   sample_text ''trait P { fn p(x:Self)->bool where Self:Sized; } fn g<T: Clone + P>(x:T)->bool{ <T as P>::p(x.clone()) } fn test()->bool{g(true)}'' = Some (18,0,False) \<and>
   definitions_of ''fn bad<T>(x:T)->bool{x}'' = Some False \<and>
   check_definitions (build_genv generated)"
  by eval

text \<open>Observe ownership across the return boundary, before dropping
  the returned closures. In the first case the original and the captured
  clone are both live. The second case transfers the only owner.\<close>
definition returned where
  "returned c name = (let ge = build_genv c in do {
     n \<leftarrow> lookup_symbol (symbols ge) (source_bytes name);
     Some (run (eval_call_with_types 256 ge [n] [] []) empty_memory) })"

fun strong_count :: "memory \<Rightarrow> nat \<Rightarrow> nat option" where
  "strong_count s i = (case at_nat (heap_cells s) i of Some (RcValue k _) \<Rightarrow> Some k | _ \<Rightarrow> None)"

definition released where
  "released s = (list_all ((=) HeapDead) (heap_cells s) \<and> list_all ((=) StackDead) (stack_slots s))"

lemma retained_capture:
  "(case returned generated ''retained'' of
      Some (ResVal (VTuple [VRc i,VRc j]),s) \<Rightarrow>
        (let t = drop_value (VRc j) s in
           i \<noteq> j \<and> strong_count s i = Some 2 \<and> strong_count s j = Some 1 \<and>
           strong_count t i = Some 1 \<and> at_nat (heap_cells t) j = Some HeapDead \<and>
           released (drop_value (VRc i) t))
    | _ \<Rightarrow> False)"
  by eval

lemma direct_capture:
  "(case returned generated ''direct'' of
      Some (ResVal (VRc j),s) \<Rightarrow> strong_count s j = Some 1 \<and>
        (case at_nat (heap_cells s) j of Some (RcValue (Suc 0) (VClosure _ [(_,VRc i)])) \<Rightarrow>
           strong_count s i = Some 1 \<and> i \<noteq> j \<and> released (drop_value (VRc j) s)
         | _ \<Rightarrow> False)
    | _ \<Rightarrow> False)"
  by eval

lemma library_config:
  "disabled_test_module (source_bytes ''#[cfg(test)] mod tests { #[test] fn f(){} }'') \<and>
   \<not> disabled_test_module (source_bytes ''#[cfg(test)] mod tests {} fn g(){}'') \<and>
   \<not> disabled_test_module (source_bytes ''#[cfg(any)] mod tests {}'') \<and>
   \<not> disabled_test_module (source_bytes ''#[cfg(test)] mod tests {'')"
  by eval

end
