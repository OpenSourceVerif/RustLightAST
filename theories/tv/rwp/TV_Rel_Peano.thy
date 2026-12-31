theory TV_Rel_Peano
imports TV_Rel_VCG
begin
context peano_layout
begin
lemma clone_vc:
  assumes a: "rep s F x n"
    and use: "\<And>w t J cells. rep t J w n \<Longrightarrow> J \<subseteq> fresh_heap s \<Longrightarrow>
      stack_slots t = stack_slots s \<Longrightarrow> heap_cells t = heap_cells s @ cells \<Longrightarrow>
      length cells = n \<Longrightarrow> Q w t"
  shows "reaches (\<lambda>k. clone_val k x) s Q"
proof -
  obtain w t J cells where run: "exec (\<lambda>k. clone_val k x) s w t" and rep: "rep t J w n"
    and f: "J \<subseteq> fresh_heap s" "stack_slots t = stack_slots s"
      "heap_cells t = heap_cells s @ cells" "length cells = n"
    using clone_exact[OF a] by blast
  show ?thesis by (rule reaches_from_exec[OF run], rule use[OF rep f])
qed
end
end
