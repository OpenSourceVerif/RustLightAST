theory Adapter_Inputs imports RustLight_Semantics.RL_Validation
begin

text \<open>The Peano case uses the ordinary evaluator. Build disjoint owned
  chains and caller slots for shared arguments, then demand that borrowed
  cells and slots survive, decoding and finally dropping the result.\<close>

definition chain_input :: "path_id \<Rightarrow> sym_id \<Rightarrow> sym_id \<Rightarrow> nat \<Rightarrow> memory \<Rightarrow> rval \<times> memory" where
  "chain_input path zero succ n s =
    fold (\<lambda>_ (v,t). (VCtor path succ [VBox (length (heap_cells t))],
           t\<lparr>heap_cells := heap_cells t @ [BoxValue v]\<rparr>))
       [0..<n] (VCtor path zero [],s)"

fun read_chain :: "nat \<Rightarrow> path_id \<Rightarrow> sym_id \<Rightarrow> sym_id \<Rightarrow> memory \<Rightarrow> rval \<Rightarrow> nat option" where
  "read_chain fuel path zero succ s v = (case fuel of 0 \<Rightarrow> None | Suc k \<Rightarrow>
     (case v of VCtor p c [] \<Rightarrow> if (p,c) = (path,zero) then Some 0 else None
       | VCtor p c [VBox h] \<Rightarrow> if (p,c) \<noteq> (path,succ) then None
          else (case at_nat (heap_cells s) h of
            Some (BoxValue w) \<Rightarrow> map_option Suc (read_chain k path zero succ s w)
          | _ \<Rightarrow> None)
       | _ \<Rightarrow> None))"

end
