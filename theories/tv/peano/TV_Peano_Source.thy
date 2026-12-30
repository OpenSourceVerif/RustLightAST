theory TV_Peano_Source
  imports "Rust.Rust_Base_Setup"
begin

definition next_nat :: "nat \<Rightarrow> nat" where
  "next_nat n = Suc n"

local_setup \<open>fn lthy =>
  let
    val (files, _) = Code_Target.produce_code lthy false [@{const_name next_nat}] "Rust" "Peano" NONE []
    val module = Bytes.content (the (AList.lookup (op =) files ["src", "Peano.rs"]))
  in Local_Theory.define ((Binding.name "stage1_module", NoSyn),
          ((Binding.name "stage1_module_def", []), HOLogic.mk_string module)) lthy |> snd end\<close>

declare stage1_module_def[code]

end
