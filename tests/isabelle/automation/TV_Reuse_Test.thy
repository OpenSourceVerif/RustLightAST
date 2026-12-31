theory TV_Reuse_Test
imports "RustLight_TV_Automation.TV_Reuse_Peano"
begin

context peano_layout
begin

declare rep_slots[tv_keep_rules] rep_same_heap[tv_keep_rules]

lemma reuse_test_branch_selection:
  assumes wrong: "\<And>v. rep s G v n \<Longrightarrow> \<exists>x. X v x"
    and body: "\<And>u v. rep u F v n \<Longrightarrow> \<exists>x y. R u v x \<and> S x y"
    and a: "rep s F w n"
    and irrelevant: "rep s G v m"
    and heap: "heap_cells t = heap_cells s"
  shows "\<exists>x y. R (t\<lparr>stack_slots := xs\<rparr>) w x \<and> S x y"
proof -
  obtain x y where a: "R (t\<lparr>stack_slots := xs\<rparr>) w x" "S x y" by tv_rec
  show ?thesis by (intro exI, rule conjI[OF a])
qed

lemma reuse_test_invoke:
  assumes body: "\<And>u. rep u F v n \<Longrightarrow> Q u v" and a: "rep s F v n"
    and heap: "heap_cells t = heap_cells s"
  shows "Q (t\<lparr>stack_slots := xs\<rparr>) v"
  by tv_invoke

lemma reuse_test_check:
  assumes a: "rep s F v n" and b: "rep s G w m" and e: "heap_cells t = heap_cells s"
  shows "rep (t\<lparr>stack_slots := xs\<rparr>) F v n"
proof -
  ML_val \<open>
    val ctx = @{context}
    fun rejected label ctxt goal =
      if is_none (Seq.pull (TV_Reuse.tactic TV_Reuse.Keep ctxt 1 (Goal.init goal)))
      then writeln ("REUSE_REJECTED " ^ label)
      else error label
    val _ = rejected "wrong footprint" ctx @{cprop "rep t G v n"}
    val _ = rejected "wrong mathematical index" ctx @{cprop "rep t F v m"}
    val _ = rejected "missing predecessor" ctx @{cprop "rep (drop_value v t) F v n"}
    val _ = rejected "insufficient depth" (Config.put TV_Reuse.depth 1 ctx)
      @{cprop "rep (t\<lparr>stack_slots := xs\<rparr>) F v n"}
  \<close>
  show ?thesis by tv_keep
qed
end

ML \<open>
val _ = TV_Preserve.symbolic @{thms peano_layout.reuse_test_branch_selection peano_layout.reuse_test_invoke peano_layout.reuse_test_check}
\<close>
end
