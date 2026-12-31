theory RL_Foundation
  imports RL_Cleanup
begin

type_synonym venv = "(ast_index \<times> place) list"
record frame =
  variables :: venv
  lexical_module :: path_id
  tenv :: ty_context

definition empty_frame :: frame where "empty_frame = \<lparr>variables = [], lexical_module = [], tenv = []\<rparr>"

text \<open>The six projections belong to one recursive family. A named
  call always receives its type arguments, including the empty list.\<close>

record evaluator =
  eval_expr_at :: "genv \<Rightarrow> frame \<Rightarrow> expr \<Rightarrow> rval action"
  eval_place_at :: "genv \<Rightarrow> frame \<Rightarrow> expr \<Rightarrow> place action"
  eval_block_at :: "genv \<Rightarrow> frame \<Rightarrow> blk \<Rightarrow> rval action"
  eval_stmt_at :: "genv \<Rightarrow> frame \<Rightarrow> stmt \<Rightarrow> frame action"
  eval_call_at :: "genv \<Rightarrow> path_id \<Rightarrow> ty list \<Rightarrow> rval list \<Rightarrow> rval action"
  eval_arms_at :: "genv \<Rightarrow> frame \<Rightarrow> place \<Rightarrow> ty \<Rightarrow> arm list \<Rightarrow> rval action"

definition timeout_evaluator :: evaluator where
  "timeout_evaluator = \<lparr>eval_expr_at = (\<lambda>_ _ _. emit ResTimeout),
      eval_place_at = (\<lambda>_ _ _. emit ResTimeout),
      eval_block_at = (\<lambda>_ _ _. emit ResTimeout),
      eval_stmt_at = (\<lambda>_ _ _. emit ResTimeout),
      eval_call_at = (\<lambda>_ _ _ _. emit ResTimeout),
      eval_arms_at = (\<lambda>_ _ _ _ _. emit ResTimeout)\<rparr>"

end
