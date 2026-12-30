theory TV_Heap_Exit_Test
imports "RustLight_TV_Automation.TV_Heap_Exit"
begin

context peano_layout
begin
lemmas [tv_exit_layout] = peano_layout_axioms

lemma keep_after_fields:
  "rep s A a i \<Longrightarrow> rep s B b j \<Longrightarrow> rep s H v n \<Longrightarrow>
   A \<inter> B = {} \<Longrightarrow> H \<inter> A = {} \<Longrightarrow> B \<inter> H = {} \<Longrightarrow>
   rep (cleanup_from (length (stack_slots s))
     (s\<lparr>stack_slots := stack_slots s @ [StackMoved,StackValue (VTuple [a,VHole,b])]\<rparr>)) H v n"
  by (tactic \<open>TV_Heap_Exit.finish @{context} 1\<close>)

lemma keep_fresh:
  "rep s A a i \<Longrightarrow> heap_cells t = heap_cells s @ cs \<Longrightarrow>
   rep t H v n \<Longrightarrow> H \<subseteq> fresh_heap s \<Longrightarrow>
   rep (drop_value a t) H v n"
  by (tactic \<open>TV_Heap_Exit.finish @{context} 1\<close>)

ML \<open>
let
  fun closes goal =
    is_some (Seq.pull (SOLVED' (TV_Heap_Exit.finish @{context}) 1
      (Goal.init (Thm.cterm_of @{context} goal))))
  val _ = TV_Certificate.require (not (closes @{prop
    "rep s A a i \<Longrightarrow> rep s H v n \<Longrightarrow> rep (drop_value a s) H v n"})) "missing separation"
  val _ = TV_Certificate.require (not (closes @{prop
    "rep s H v n \<Longrightarrow> rep s H v (Suc n)"})) "wrong result"
in () end
\<close>
end
end
