theory RL_Generated_Test
  imports RL_Validation
begin

rust_import generated = "fixtures/generated.rs"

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
   sample_text ''fn test()->bool { fn g<T>(x:T)->bool{x} g(1u8) }'' = Some (15,0,True) \<and>
   sample_text ''fn test()->bool { let x = true; fn g()->bool{x} g() }'' = Some (18,0,False) \<and>
   sample_text ''fn test()->bool { let x = true; let r = &x; fn g(x:&mut bool)->bool{*x} g(r) }'' = Some (18,0,False)"
  by eval

end
