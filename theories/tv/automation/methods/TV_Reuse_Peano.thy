theory TV_Reuse_Peano
imports TV_Reuse "RustLight_TV.TV_Peano"
begin

context peano_layout
begin
lemma rep_slots:
  "rep s F v n \<Longrightarrow> rep (s\<lparr>stack_slots := xs\<rparr>) F v n"
  by (rule rep_frame, assumption) simp
lemma rep_same_heap:
  "rep s F v n \<Longrightarrow> heap_cells t = heap_cells s \<Longrightarrow> rep t F v n"
  by (rule rep_frame, assumption) simp
end
end
