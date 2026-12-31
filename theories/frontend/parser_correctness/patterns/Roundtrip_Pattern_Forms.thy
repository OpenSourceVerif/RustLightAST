theory Roundtrip_Pattern_Forms
  imports Roundtrip_Binding_Patterns
begin

record match_rendered_pattern =
  match_pattern_ast :: pat
  match_pattern_text :: string
  match_pattern_tokens :: "lexeme list"
  match_pattern_steps :: nat

hide_const (open) match_rendered_pattern.fields match_rendered_pattern.more

context begin

definition scans_at_binder_separator where
  "scans_at_binder_separator steps text ts =
      (\<forall>n c rest a st. c = CHR ''|'' \<or> c = CHR '':'' \<longrightarrow>
        lx_scan (steps + n) (text @ c # rest) a st =
          lx_scan n (c # rest) (rev ts @ a) st)"

lemma closed_scan_binder:
  "scans_closed_piece steps text ts \<Longrightarrow> scans_at_binder_separator steps text ts"
  unfolding scans_closed_piece_def scans_at_binder_separator_def by blast

definition binder_pattern_form where
  "binder_pattern_form f =
    (binder_front (match_pattern_text f) \<and>
     opaque_angle_chunk (ty_sym '':'') 0 (match_pattern_tokens f) \<and>
     scans_at_binder_separator (match_pattern_steps f) (match_pattern_text f) (match_pattern_tokens f))"

definition match_rendered_pattern_valid :: "symtab \<Rightarrow> match_rendered_pattern \<Rightarrow> bool" where
  "match_rendered_pattern_valid tab f =
     (pattern_text tab (match_pattern_ast f) = match_pattern_text f \<and>
      scans_as (match_pattern_steps f) (match_pattern_text f) (match_pattern_tokens f) \<and>
      (\<exists>c cs. match_pattern_text f = c # cs \<and> \<not> lx_space c) \<and>
      match_pattern_steps f \<le> length (match_pattern_text f) \<and>
      \<not> ty_starts (ty_sym ''|'') (match_pattern_tokens f) \<and>
      token_name ''if'' \<notin> set (match_pattern_tokens f) \<and>
      ty_sym ''=>'' \<notin> set (match_pattern_tokens f) \<and>
      (\<forall>n. 2 * weight (match_pattern_tokens f) + 1 \<le> n \<longrightarrow>
        read_pattern n tab (match_pattern_tokens f) = Some (match_pattern_ast f)))"

definition match_binding_pattern where
  "match_binding_pattern p =
     \<lparr>match_pattern_ast = binding_pattern_ast p, match_pattern_text = binding_pattern_text p,
      match_pattern_tokens = binding_pattern_tokens p, match_pattern_steps = binding_pattern_steps p\<rparr>"

private lemma match_parameter_head_start:
  assumes "parameter_head_valid tab p"
  shows "\<exists>c cs. parameter_head_text p = c # cs \<and> \<not> lx_space c"
proof (cases p)
  case Anonymous
  then show ?thesis by (simp add: lx_space_def)
next
  case (Named m n i)
  have name: "printed_identifier n" using assms unfolding Named by simp
  have start: "\<exists>c cs. n = c # cs \<and> \<not> lx_space c"
    using name by (cases n; auto simp: printed_identifier_def simple_identifier_def lx_space_def lx_name_start_def)
  show ?thesis
  proof (cases m)
    case Shared
    show ?thesis unfolding Named Shared by (simp only: parameter_head_text.simps mut_text.simps append_Nil start)
  next
    case Mut
    then show ?thesis unfolding Named by (simp add: lx_space_def)
  qed
qed

private lemma match_parameter_head_cost:
  assumes "parameter_head_valid tab p"
  shows "parameter_head_steps p \<le> length (parameter_head_text p)"
proof (cases p)
  case Anonymous
  then show ?thesis by simp
next
  case (Named m name i)
  then have "printed_identifier name" using assms by simp
  then have nonempty: "name \<noteq> []"
    by (auto simp: printed_identifier_def simple_identifier_def)
  show ?thesis unfolding Named using nonempty by (cases m; cases name; simp_all)
qed

lemma match_binding_pattern_valid:
  assumes "binding_pattern_valid tab p"
  shows "match_rendered_pattern_valid tab (match_binding_pattern p)"
proof -
  note flat = binding_pattern_flat[of "''=>''" p] binding_pattern_flat[of "''|''" p]
  have arrow: "ty_sym ''=>'' \<notin> set (binding_pattern_tokens p)"
  proof
    assume arrow: "ty_sym ''=>'' \<in> set (binding_pattern_tokens p)"
    have "\<not> ty_same_atom (ty_sym ''=>'') (ty_sym ''=>'')"
      using flat(1) arrow unfolding flat_chunk_def list_all_iff by simp
    then show False by (simp add: ty_sym_def)
  qed
  have bar: "\<not> ty_starts (ty_sym ''|'') (binding_pattern_tokens p)"
  proof (cases "binding_pattern_tokens p")
    case Nil
    then show ?thesis by simp
  next
    case (Cons t ts)
    have "\<not> ty_same_atom t (ty_sym ''|'')" using flat(2) unfolding Cons flat_chunk_def by simp
    then show ?thesis unfolding Cons by (cases t; auto simp: ty_sym_def)
  qed
  have no_keyword: "binding_name s \<Longrightarrow> s \<noteq> ''if''" for s
    by (auto simp: binding_name_def decl_name_def ty_ident_def)
  have head_no_if: "token_name ''if'' \<notin> set (parameter_head_tokens h)"
    if "parameter_head_valid tab h" for h
  proof (cases h)
    case Anonymous
    then show ?thesis by (simp add: token_name_def)
  next
    case (Named m s i)
    have "s \<noteq> ''if''" using that unfolding Named by (simp add: no_keyword)
    then show ?thesis unfolding Named by (cases m; simp add: token_name_def)
  qed
  have no_if: "token_name ''if'' \<notin> set (binding_pattern_tokens p)"
  proof (cases p)
    case (BindingHead h)
    then have valid: "parameter_head_valid tab h" using assms by simp
    show ?thesis unfolding BindingHead binding_pattern_tokens.simps by (rule head_no_if[OF valid])
  next
    case (BindingReference m child)
    then show ?thesis by (cases m; simp add: token_name_def ty_sym_def)
  next
    case (BindingAt m s i child)
    have "parameter_head_valid tab (Named m s i)" using assms unfolding BindingAt by simp
    from head_no_if[OF this] show ?thesis unfolding BindingAt binding_pattern_tokens.simps
      by (simp add: token_name_def ty_sym_def)
  qed
  have start: "\<exists>c cs. binding_pattern_text p = c # cs \<and> \<not> lx_space c"
  proof (cases p)
    case (BindingHead h)
    have "parameter_head_valid tab h" using assms unfolding BindingHead by simp
    from match_parameter_head_start[OF this] show ?thesis unfolding BindingHead by simp
  next
    case (BindingReference m child)
    then show ?thesis by (simp add: lx_space_def)
  next
    case (BindingAt m s i child)
    have "parameter_head_valid tab (Named m s i)" using assms unfolding BindingAt by simp
    from match_parameter_head_start[OF this] obtain c cs where start: "parameter_head_text (Named m s i) = c # cs" "\<not> lx_space c" by blast
    show ?thesis unfolding BindingAt binding_pattern_text.simps start(1) using start(2) by auto
  qed
  have cost: "binding_pattern_steps p \<le> length (binding_pattern_text p)"
    using assms
  proof (induction p)
    case (BindingHead h)
    then have head: "parameter_head_valid tab h" by simp
    show ?case using match_parameter_head_cost[OF head] by simp
  next
    case (BindingReference m child)
    then have "binding_pattern_steps child \<le> length (binding_pattern_text child)" by simp
    then show ?case by (cases m; simp add: parens_def enclosure_def; arith)
  next
    case (BindingAt m s i child)
    then have head: "parameter_head_valid tab (Named m s i)" and child: "binding_pattern_steps child \<le> length (binding_pattern_text child)" by simp_all
    show ?case using match_parameter_head_cost[OF head] child by (simp only: binding_pattern_steps.simps binding_pattern_text.simps parens_def enclosure_def
        length_append list.size; arith)
  qed
  show ?thesis unfolding match_rendered_pattern_valid_def match_binding_pattern_def
    using print_binding_pattern[OF assms, of False, folded pattern_text_def] scan_binding_pattern[OF assms]
      start cost arrow bar no_if read_binding_pattern[OF assms] by simp
qed

end

end
