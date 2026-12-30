theory RL_Ownership
  imports RL_Foundation
begin

fun callable_copy :: "rval \<Rightarrow> bool" where
  "callable_copy (VFunction _) = True" | "callable_copy (VInstance _ _) = True"
| "callable_copy (VClosure (ClosureCode _ _ _ cp _ _) _) = cp"
| "callable_copy _ = False"

text \<open>The erased callable signature alone cannot decide Copy. A plain
  function item and a closure owning a Box may have the same signature.\<close>
fun transfer :: "genv \<Rightarrow> ty \<Rightarrow> place \<Rightarrow> rval action" where
  "transfer ge (TyDynFn _ _) p = do {
     v \<leftarrow> read_place p; if callable_copy v then pure_v v else move_place p }"
| "transfer ge t p = read_or_move ge t p"

end
