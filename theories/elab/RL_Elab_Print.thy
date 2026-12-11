theory RL_Elab_Print
  imports RL_Typing
begin

lemma written_surface [simp]: "written_path (surface_path p) = written_path p"
  by (simp add: surface_path_def)

lemma assoc_path_surface [simp]:
  "assoc_path_text tab (surface_path p) ts n = assoc_path_text tab p ts n"
  by (simp add: assoc_path_text_def)

lemma ident_surface [simp]: "ident_text tab (surface_ident x) = ident_text tab x"
  by (cases x) simp_all

lemma type_surface [simp]: "type_text tab (surface_ty t) = type_text tab t"
  by (induction t) (simp_all add: comp_def cong: map_cong)

lemma binder_surface [simp]: "pattern_text_in tab nested (surface_binder m (surface_ident x)) =
    mut_text m @ ident_text tab x"
  by (cases m; cases x; simp)

lemma ctor_surface [simp]:
  "pattern_text_in tab nested (surface_ctor p ps) = pattern_text_in tab nested (PCtor p ps)"
  by (cases "written_path p" rule: list.exhaust; cases ps)
     (auto simp: surface_ctor_def path_text_def split: list.splits)

lemma snd_member [simp]: "snd x \<in> Basic_BNFs.snds x"
  by (cases x) simp

lemma pattern_surface [simp]: "pattern_text_in tab nested (surface_pat p) = pattern_text_in tab nested p"
  apply (induction p arbitrary: nested)
  apply (simp_all add: comp_def case_prod_unfold map_prod_def cong: map_cong)
  subgoal for args by (cases args; simp add: comp_def cong: map_cong)
  done

lemma printed_pattern_surface [simp]: "pattern_text tab (surface_pat p) = pattern_text tab p"
  by (simp add: pattern_text_def)

lemma if_clause_surface [simp]:
  "if_clause_text tab (map_option surface_pat p, s) = if_clause_text tab (p, s)"
  by (cases p; simp add: if_clause_text_def)

lemma fields_surface [simp]: "fields_text tab (surface_fields fs) = fields_text tab fs"
  by (cases fs) (simp_all add: comp_def map_prod_def case_prod_unfold)

lemma sig_surface [simp]: "signature_text tab (surface_sig sig) = signature_text tab sig"
  by (cases sig) (simp add: optional_text_def map_prod_def case_prod_unfold comp_def split: option.splits)

lemma else_surface [simp]: "else_text (map_option surface_expr a) s = else_text a s"
  proof (cases a)
  case None then show ?thesis by simp
next
  case (Some e)
  obtain k t where e: "e = Expr k t" by (cases e)
  show ?thesis by (cases k; cases s; simp add: Some e else_text_def)
qed

definition named_field_callee :: "expr \<Rightarrow> bool" where
  "named_field_callee e = (case e of Expr (EField _ (NamedField _)) _ \<Rightarrow> True | _ \<Rightarrow> False)"

lemma named_field_surface [simp]: "named_field_callee (surface_expr e) = named_field_callee e"
proof -
  obtain k t where e: "e = Expr k t" by (cases e)
  show ?thesis by (cases k; simp add: e named_field_callee_def split: member.splits)
qed

lemma callee_text_case:
  "(case e of Expr (EField _ (NamedField _)) _ \<Rightarrow> a | _ \<Rightarrow> b) =
    (if named_field_callee e then a else b)"
  by (simp add: named_field_callee_def split: expr.splits ekind.splits member.splits)

lemma ends_in_cast_surface [simp]: "ends_in_cast (surface_expr e) = ends_in_cast e"
  by (induction e rule: ends_in_cast.induct) simp_all

lemma expression_surface:
  "\<forall>prec. expression_text tab prec (surface_expr e) = expression_text tab prec e"
  "\<forall>prec. expression_kind_text tab prec (surface_ekind k) = expression_kind_text tab prec k"
  "arm_text tab (surface_arm a) = arm_text tab a"
  "block_text tab (surface_blk b) = block_text tab b"
  "statement_text tab (surface_stmt s) = statement_text tab s"
  "function_text tab (surface_fn_decl f) = function_text tab f"
  apply (induction e and k and a and b and s and f rule: expr.induct ekind.induct arm.induct blk.induct stmt.induct fn_decl.induct)
  apply (simp_all add: comp_def case_prod_unfold map_prod_def optional_text_def turbofish_def callee_text_case
     cong: map_cong split: option.splits)
  subgoal for c yes alt by (cases alt; simp)
  subgoal for p e yes alt by (cases alt; simp)
  subgoal for clauses yes alt by (cases alt; simp)
  done

lemma item_surface [simp]: "item_text tab (surface_item i) = item_text tab i"
  apply (induction i)
  apply (simp_all add: expression_surface comp_def map_prod_def case_prod_unfold cong: map_cong split: option.splits)
  apply (auto simp: comp_def map_prod_def case_prod_unfold split: fields.splits option.splits)
  done

lemma module_surface [simp]: "print_module tab (surface_module md) = print_module tab md"
  by (cases md) (simp add: comp_def)

lemma module_pair_surface:
  "(case surface_module md of Module p _ \<Rightarrow> (p, print_module tab (surface_module md))) =
   (case md of Module p _ \<Rightarrow> (p, print_module tab md))"
  by (cases md) (simp add: comp_def)

lemma surface_preserves_print [simp]: "print_crate (surface_crate c) = print_crate c"
  by (cases c) (simp add: comp_def module_pair_surface)

lemma certified_print: "certify_surface c proposed = Some d \<Longrightarrow> print_crate d = print_crate c"
proof -
  assume "certify_surface c proposed = Some d"
  then have "surface_crate d = surface_crate c"
    by (cases proposed) (auto simp: certify_surface_def split: if_splits)
  from arg_cong[OF this, of print_crate] show ?thesis by simp
qed

theorem resolve_preserves_print:
  "resolve_crate ge c = Some c' \<Longrightarrow> print_crate c' = print_crate c"
  unfolding resolve_crate_def by (rule certified_print)

theorem elaborate_preserves_print:
  "elaborate_crate ge c = Some c' \<Longrightarrow> print_crate c' = print_crate c"
  by (auto split: option.splits crate.splits if_splits dest: certified_print)

end
