theory Roundtrip_Expression_Structs
  imports Roundtrip_Source_Struct_Expr
begin

context begin

lemma source_struct_printed_names:
  assumes "plain_path_valid tab p" "list_all (struct_field_source_form tab) fs"
  shows "printed_token_names_known tab (struct_expr_tokens p fs)"
proof -
  have fields: "list_all (\<lambda>f. printed_token_names_known tab (struct_field_tokens f)) fs"
    using assms(2) by (auto simp: struct_field_source_form_def list_all_iff)
  have joined: "printed_token_names_known tab (join_tokens (ty_sym '','') (map struct_field_tokens fs))"
    using fields by (induction fs; simp add: printed_token_names_known_def ty_sym_def list_all_append)
  show ?thesis
    using plain_path_tokens_known[OF assms(1)] joined
    by (simp add: struct_expr_tokens_def struct_expr_inner_def delimited_expr_tokens_def
        printed_token_names_known_def list_all_append)
qed

lemma expression_image_struct:
  assumes path: "plain_path_valid tab p" and types: "list_all (type_path_tree_valid tab) gs"
    and fields: "list_all (struct_field_source_form tab) fs"
  shows "expression_image tab (typed_struct_ast tab p gs fs)"
proof -
  let ?ts = "typed_struct_tokens p gs fs"
  let ?xs = "typed_struct_text p gs fs"
  let ?e = "typed_struct_ast tab p gs fs"
  have valid: "list_all (struct_field_valid tab) fs" using fields by (auto simp: struct_field_source_form_def list_all_iff)
  have names: "printed_token_names_known tab ?ts"
    using source_struct_printed_names[OF path fields] method_type_names[OF types]
    by (simp add: printed_token_names_known_def struct_expr_tokens_def typed_struct_tokens_def)
  have clean: "ty_sym sep \<notin> set ?ts" if sep: "sep = '';'' \<or> sep = ''=>''" for sep
  proof -
    have relative: "ty_sym sep \<notin> set (written_path_tokens ns)" for ns using sep by (induction ns; auto simp: ty_sym_def)
    have plain: "ty_sym sep \<notin> set (plain_type_tokens p)" using relative sep by (cases p; auto simp: ty_sym_def)
    have generic: "ty_sym sep \<notin> set (method_type_tokens gs)"
    proof (cases "gs = []")
      case True
      then show ?thesis by (simp add: method_type_tokens_def)
    next
      case False
      show ?thesis unfolding method_type_tokens_def
        by (simp only: False if_False; rule turbofish_path_tree_no_marker[OF False]; use sep in auto)
    qed
    show ?thesis using plain generic by (simp add: typed_struct_tokens_def ty_sym_def)
  qed
  have start: "\<exists>c cs. ?xs = c # cs \<and> \<not> lx_space c" using printed_item_path_starts[OF path]
    by (auto simp: typed_struct_text_def)
  have semi: "ty_sym '';'' \<notin> set ?ts" and arrow: "ty_sym ''=>'' \<notin> set ?ts" by (rule clean; simp)+
  have scan: "scanned_expression tab ?xs ?ts"
    using scan_typed_struct_expr[OF path types valid] typed_struct_width[OF path types valid] start names semi
    unfolding scanned_expression_def by blast
  have last: "last ?ts \<noteq> ty_sym '',''" by (simp add: typed_struct_tokens_def ty_sym_def)
  have front: "expression_front q ?e ?xs ?ts" for q unfolding typed_struct_tokens_def typed_struct_text_def
    by (rule path_expression_front[OF path])
  have read: "reads_to_suffix tab q ?ts ?e" for q
  proof (rule prefix_reads_to_suffix)
    fix k rest
    assume budget: "4 * weight ?ts \<le> k"
    have count: "weight ?ts = weight (plain_type_tokens p) + weight (method_type_tokens gs) + Suc (weight (struct_expr_inner fs))"
      unfolding typed_struct_tokens_def weight_append by (simp add: weight_def add.assoc)
    have enough: "4 * weight (struct_expr_inner fs) + 4 \<le> k" using budget unfolding count by arith
    obtain n where k: "k = Suc n" and n: "4 * weight (struct_expr_inner fs) + 2 \<le> n"
      using enough by (cases k; auto)
    show "read_prefix k tab True (?ts @ rest) = Some (?e,rest)"
      unfolding k by (rule read_typed_struct_prefix[OF path types valid n])
  qed
  show ?thesis
  proof (rule expression_image_by_precedence[OF print_typed_struct_expr[OF path types valid], where ts="?ts"])
    fix q :: nat assume "q \<le> 0"
    then show "expression_piece tab q ?e ?xs ?ts"
      by (simp add: expression_piece_def scan front last arrow read postfix_precedence_def)
  qed
qed

private lemma read_struct_field_image:
  assumes read: "field_expr tab (read_expr k tab True 0) ts = Some (f,rest)"
    and source: "list_all (source_token_valid tab) ts"
    and child: "\<And>input e suffix. read_expr k tab True 0 input = Some (e,suffix) \<Longrightarrow>
      list_all (source_token_valid tab) input \<Longrightarrow>
      expression_image tab e \<and> list_all (source_token_valid tab) suffix"
  shows "\<exists>x. struct_field_source_form tab x \<and> struct_field_ast x = f \<and> list_all (source_token_valid tab) rest"
proof -
  obtain i after where key: "take_name tab ts = Some (i,after)"
    using read unfolding field_expr_def by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
  obtain s where id: "ts = Atom NameTok s # after" "printed_identifier s" "symbol tab s = Some i" "decl_name s"
    by (rule read_source_declared_name[OF key source_tokens_are_lexed[OF source]])
  have after: "list_all (source_token_valid tab) after" using source unfolding id(1) by simp
  note body = read[simplified field_expr_def key Option.bind.simps prod.case]
  show ?thesis
  proof (cases "ty_starts (ty_sym '':'') after")
    case True
    obtain e where read: "read_expr k tab True 0 (tl after) = Some (e,rest)" and f: "f = (i,e)"
      using body True by (auto simp: apfst_def map_option_eq_Some split: prod.splits)
    have source: "list_all (source_token_valid tab) (tl after)" using after by (cases after; simp)
    have image: "expression_image tab e" and rest: "list_all (source_token_valid tab) rest"
      using child[OF read source] by simp_all
    obtain form where form: "source_argument_form tab form e" by (rule expression_image_argument[OF image])
    have form: "printed_argument_valid tab form" "argument_ast form = e"
      "printed_token_names_known tab (argument_tokens form)"
      using form by (simp_all add: source_argument_form_def)
    let ?field = "StructField s i form"
    have valid: "struct_field_valid tab ?field" using id(2-4) form(1) by simp
    have known: "printed_token_names_known tab (struct_field_tokens ?field)"
      by (rule struct_field_names[OF valid]; use form(3) in simp)
    show ?thesis using valid known form(2) rest unfolding f struct_field_source_form_def
      by (intro exI[of _ ?field]; simp add: binary_argument_def)
  next
    case False
    have f: "f = (i,expr_node (EVar (Raw i)))" and rest: "rest = after" using body False by simp_all
    have word: "ty_ident s" using id(4) by (simp add: decl_name_def)
    have name: "printed_token_names_known tab [Atom NameTok s]"
      using id(3) word by (simp add: printed_token_names_known_def ty_ident_def)
    let ?field = "StructField s i (binary_argument (Variable s i))"
    have var: "binary_tree_valid tab (Variable s i)" using id(2-4) word by simp
    have valid: "struct_field_valid tab ?field" using id(2-4) binary_argument_valid[OF var] by simp
    have known: "printed_token_names_known tab (struct_field_tokens ?field)"
      by (rule struct_field_names[OF valid]; use name in \<open>simp add: binary_argument_def\<close>)
    show ?thesis using valid known after unfolding f rest struct_field_source_form_def binary_argument_def
      by (intro exI[of _ ?field]; simp add: binary_argument_def)
  qed
qed

lemma read_struct_image:
  assumes read: "source_path_expression_reader n tab records (read_expr k tab True 0) ts =
      Some (expr_node (EStruct p args fields),rest)"
    and child: "\<And>input e suffix. read_expr k tab True 0 input = Some (e,suffix) \<Longrightarrow>
      list_all (source_token_valid tab) input \<Longrightarrow>
      expression_image tab e \<and> list_all (source_token_valid tab) suffix"
    and source: "list_all (source_token_valid tab) ts"
  shows "expression_image tab (expr_node (EStruct p args fields)) \<and> list_all (source_token_valid tab) rest"
proof -
  have not_struct: "make_path_expr tab ids tys \<noteq> expr_node (EStruct p args fields)" for ids tys
    by (cases ids; auto simp: make_path_expr_def expr_node_def split: list.splits)
  note reader = read[unfolded source_path_expression_reader_def]
  obtain ids after where name: "read_path tab ts = Some (ids,after)"
    using reader by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
  note partial = reader[simplified name Option.bind.simps prod.case]
  obtain tys tail where ty: "generic_args n tab after = Some (tys,tail)"
    using partial by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
  let ?field_reader = "field_expr tab (read_expr k tab True 0)"
  obtain body where tail: "tail = Group Curly body # rest" and p: "p = source_path ids" "args = tys"
    and body: "whole (delimited_list (Suc (length body)) ?field_reader) body = Some fields"
    using partial[simplified ty Option.bind.simps prod.case]
    by (cases tail; auto simp: map_option_eq_Some expr_node_def not_struct[unfolded expr_node_def]
        split: if_splits lexeme.splits delim.splits prod.splits)
  obtain path where path: "plain_path_valid tab path" "plain_type_ids path = ids" "ts = plain_type_tokens path @ after"
    using read_path_image[OF name source] by blast
  have after: "list_all (source_token_valid tab) after" using source unfolding path(3) by (simp add: list_all_append)
  obtain gs where gs: "list_all (type_path_tree_valid tab) gs" "map (type_path_tree_ast tab) gs = tys"
    and remaining: "list_all (source_token_valid tab) (Group Curly body # rest)"
    using read_source_generic_path_arguments[OF ty[unfolded tail] after] by blast
  have inside: "list_all (source_token_valid tab) body" and rest: "list_all (source_token_valid tab) rest"
    using remaining by (simp_all add: source_token_valid_def list_all_iff)
  have forms: "\<exists>fs. list_all (struct_field_source_form tab) fs \<and> map struct_field_ast fs = fields"
  proof (rule read_complete_delimited_source_images[where supported="\<lambda>_. True", OF body inside])
    show "list_all (\<lambda>_. True) fields" by (simp add: list_all_iff)
  next
    fix input x suffix assume read: "?field_reader input = Some (x,suffix)" and "True"
      and source: "list_all (source_token_valid tab) input"
    show "\<exists>f. struct_field_source_form tab f \<and> struct_field_ast f = x \<and> list_all (source_token_valid tab) suffix"
      by (rule read_struct_field_image[OF read source]; rule child; assumption)
  qed
  then obtain fs where fs: "list_all (struct_field_source_form tab) fs" "map struct_field_ast fs = fields" by blast
  have ast: "typed_struct_ast tab path gs fs = expr_node (EStruct p args fields)"
    unfolding typed_struct_ast_def path(2) p gs(2) fs(2) by (rule refl)
  show ?thesis using expression_image_struct[OF path(1) gs(1) fs(1)] rest unfolding ast by blast
qed

end

end
