theory Roundtrip_Expression_Prefixes
  imports Roundtrip_Trait_Calls
begin

context begin

private lemma read_path_value_shape:
  assumes read: "source_path_expression_reader n tab records parse ts = Some (e,rest)"
  shows "source_binary_expr e \<or> source_generic_path_value e \<or> (\<exists>p args fields. e = expr_node (EStruct p args fields))"
proof -
  have path: "source_binary_expr (make_path_expr tab p args) \<or> source_generic_path_value (make_path_expr tab p args)"
    for p args by (cases p; cases args; auto simp: make_path_expr_def expr_node_def source_generic_path_value_def split: list.splits)
  obtain p more tys tail where a: "read_path tab ts = Some (p,more)" "generic_args n tab more = Some (tys,tail)"
    using read unfolding source_path_expression_reader_def by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
  have assoc: "tys \<noteq> [] \<Longrightarrow> source_generic_path_value (expr_node (EAssocPath (source_path p) tys i))" for i
    by (auto simp: source_generic_path_value_def)
  show ?thesis using read[simplified source_path_expression_reader_def a Option.bind.simps prod.case] path[of p tys]
    by (cases tail; auto simp: map_option_eq_Some intro: assoc split: if_splits lexeme.splits delim.splits prod.splits)
qed

private lemma read_path_image_expression:
  assumes read: "source_path_expression_reader fuel tab records (read_expr n tab True 0) ts = Some (e,rest)"
    and prefix: "read_prefix (Suc n) tab records ts = Some (e,rest)"
    and source: "list_all (source_token_valid tab) ts"
    and child: "\<And>input x suffix. read_expr n tab True 0 input = Some (x,suffix) \<Longrightarrow>
      list_all (source_token_valid tab) input \<Longrightarrow>
      expression_image tab x \<and> list_all (source_token_valid tab) suffix"
  shows "expression_image tab e \<and> list_all (source_token_valid tab) rest"
  using read_path_value_shape[OF read]
proof (elim disjE exE)
  assume binary: "source_binary_expr e"
  show ?thesis by (rule read_binary_prefix_image[OF prefix source binary])
next
  assume shape: "source_generic_path_value e"
  obtain p fs m where p: "plain_path_valid tab p" and fs: "list_all (type_path_tree_valid tab) fs" "fs \<noteq> []"
    and m: "generic_path_member_valid tab m" and ast: "generic_path_value_ast tab p fs m = e"
    and tail: "list_all (source_token_valid tab) rest"
    by (rule source_direct_generic_path_form[OF shape read source])
  show ?thesis using expression_image_generic_path[OF p fs m] tail unfolding ast by blast
next
  fix p args fields assume ast: "e = expr_node (EStruct p args fields)"
  show ?thesis unfolding ast by (rule read_struct_image[OF read[unfolded ast] _ source]; rule child; assumption)
qed

private lemma read_group_image:
  assumes read: "read_prefix (Suc n) tab records (Group d inner # ts) = Some (e,rest)"
    and source: "list_all (source_token_valid tab) (Group d inner # ts)"
    and ordinary: "d \<noteq> Curly" and nonlit: "read_lit (Group d inner) = None"
    and child: "\<And>input x suffix. read_expr n tab True 0 input = Some (x,suffix) \<Longrightarrow>
      list_all (source_token_valid tab) input \<Longrightarrow>
      expression_image tab x \<and> list_all (source_token_valid tab) suffix"
  shows "expression_image tab e \<and> list_all (source_token_valid tab) rest"
proof -
  let ?reader = "delimited_list (Suc (length inner)) (read_expr n tab True 0)"
  have source: "list_all (source_token_valid tab) inner" and ts: "list_all (source_token_valid tab) ts"
    using source by (simp_all add: source_token_valid_def list_all_iff)
  have branch: "(case d of
      Round \<Rightarrow> do { es \<leftarrow> whole ?reader inner;
          case es of [x] \<Rightarrow> Some ((if inner \<noteq> [] \<and> last inner = ty_sym '','' then expr_node (ETuple [x]) else x),ts)
          | _ \<Rightarrow> Some (expr_node (ETuple es),ts) }
    | Square \<Rightarrow> map_option (\<lambda>es. (expr_node (EArray es),ts)) (whole ?reader inner)
    | Curly \<Rightarrow> None) = Some (e,rest)"
    using read ordinary by (subst (asm) read_prefix.simps(2); simp only: Let_def list.case lexeme.case nonlit option.case;
        cases d; simp only: delim.case; blast)
  obtain es where args: "whole ?reader inner = Some es"
    using branch by (cases "whole ?reader inner"; cases d; simp)
  have images: "\<exists>fs. list_all (argument_image tab) fs \<and> map argument_ast fs = es"
    by (rule read_argument_images[OF args source]; rule child; assumption)
  then obtain fs where forms: "list_all (argument_image tab) fs" and es: "map argument_ast fs = es" by blast
  show ?thesis
  proof (cases d)
    case Square
    show ?thesis using branch ts expression_image_array[OF forms] by (simp add: Square args es)
  next
    case Round
    have ne: "inner \<noteq> []" using nonlit by (auto simp: Round read_lit_def)
    have es_ne: "es \<noteq> []" using source_read_whole[OF args] ne
      by (auto simp: Option.bind_eq_Some_conv apfst_def map_option_eq_Some split: prod.splits if_splits)
    have fs_ne: "fs \<noteq> []" using es es_ne by auto
    have tuple: "expression_image tab (expr_node (ETuple es))" using expression_image_tuple[OF forms fs_ne] unfolding es .
    have cases: "rest = ts \<and> (e = expr_node (ETuple es) \<or> (es = [e] \<and> last inner \<noteq> ty_sym '',''))"
      using branch ne by (cases es; auto simp: Round args split: list.splits if_splits)
    have grouped: "expression_image tab e" if equal: "es = [e]"
    proof -
      obtain suffix where step: "read_expr n tab True 0 inner = Some (e,suffix)"
        by (rule first_of_single_delimited[OF args[unfolded equal]])
      show ?thesis using child[OF step source] by simp
    qed
    show ?thesis using cases tuple grouped ts by blast
  next
    case Curly
    with ordinary show ?thesis by simp
  qed
qed

private lemma ordinary_atom_readers:
  assumes prefix: "read_prefix (Suc n) tab records (Atom k s # ts) = Some (e,rest)"
    and nonlit: "read_lit (Atom k s) = None"
    and ordinary: "\<not> starts_block_expression (Atom k s # ts)"
  defines "tokens \<equiv> Atom k s # ts"
  shows "source_binary_expr e \<or>
      source_path_expression_reader (ty_fuel tokens) tab records (read_expr n tab True 0) tokens = Some (e,rest) \<or>
      read_trait_call (ty_fuel tokens) tab (delimited_list (ty_fuel tokens) (read_expr n tab True 0)) tokens = Some (e,rest) \<or>
      (\<exists>params ret b moved. e = expr_node (EClosure moved params ret b)) \<or>
      (\<exists>op a. e = expr_node (EUnOp op a) \<and> read_expr n tab records unary_precedence ts = Some (a,rest)) \<or>
      (\<exists>m more a. take_mut ts = (m,more) \<and> e = expr_node (EBorrow m a) \<and>
         read_expr n tab records unary_precedence more = Some (a,rest))"
proof -
  have closure: "read_closure fuel tab parse moved input = Some (e,rest) \<Longrightarrow>
      \<exists>params ret b moved. e = expr_node (EClosure moved params ret b)" for fuel parse moved input
    unfolding read_closure_def by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
  have panic: "parse_panic inner = Some kind \<Longrightarrow> source_binary_expr (expr_node kind)" for inner kind
    by (auto simp: parse_panic_def expr_node_def split: list.splits lexeme.splits lex_kind.splits option.splits lit.splits)
  show ?thesis unfolding tokens_def
    using prefix ordinary
    apply (subst (asm) read_prefix.simps(2))
    apply (simp only: Let_def list.case lexeme.case nonlit option.case)
    apply (fold source_path_expression_reader_def)
    by (cases k; auto simp: map_option_eq_Some apfst_def intro: closure panic
      split: if_splits list.splits lexeme.splits delim.splits option.splits prod.splits)
qed

lemma read_expression_image_prefix:
  assumes prefix: "read_prefix (Suc n) tab records ts = Some (e,rest)"
    and source: "list_all (source_token_valid tab) ts"
    and child: "\<And>rec q input x suffix. read_expr n tab rec q input = Some (x,suffix) \<Longrightarrow>
      list_all (source_token_valid tab) input \<Longrightarrow>
      expression_image tab x \<and> list_all (source_token_valid tab) suffix"
    and block: "starts_block_expression ts \<Longrightarrow>
      expression_image tab e \<and> list_all (source_token_valid tab) rest"
    and closure: "\<And>moved params ret b. e = expr_node (EClosure moved params ret b) \<Longrightarrow>
      expression_image tab e \<and> list_all (source_token_valid tab) rest"
  shows "expression_image tab e \<and> list_all (source_token_valid tab) rest"
proof (cases "starts_block_expression ts")
  case True
  then show ?thesis by (rule block)
next
  case False
  obtain t more where ts: "ts = t # more" using prefix by (cases ts; auto)
  have tail: "list_all (source_token_valid tab) more" using source unfolding ts by simp
  show ?thesis
  proof (cases "read_lit t")
    case (Some l)
    have shape: "source_binary_expr e" using prefix[unfolded ts]
      by (subst (asm) read_prefix.simps(2); auto simp: Some expr_node_def)
    show ?thesis by (rule read_binary_prefix_image[OF prefix source shape])
  next
    case None
    show ?thesis
    proof (cases t)
      case (Group d inner)
      have d: "d \<noteq> Curly" using False unfolding ts Group by auto
      show ?thesis by (rule read_group_image[OF prefix[unfolded ts Group] source[unfolded ts Group] d None[unfolded Group]];
          rule child; assumption)
    next
      case (Atom k s)
      from ordinary_atom_readers[OF prefix[unfolded ts Atom] None[unfolded Atom] False[unfolded ts Atom]]
      show ?thesis
      proof (elim disjE exE conjE)
        assume atom: "source_binary_expr e"
        show ?thesis by (rule read_binary_prefix_image[OF prefix source atom])
      next
        assume path: "source_path_expression_reader (ty_fuel (Atom k s # more)) tab records (read_expr n tab True 0)
          (Atom k s # more) = Some (e,rest)"
        show ?thesis by (rule read_path_image_expression[OF path prefix[unfolded ts Atom] source[unfolded ts Atom]];
            rule child; assumption)
      next
        assume trait: "read_trait_call (ty_fuel (Atom k s # more)) tab
            (delimited_list (ty_fuel (Atom k s # more)) (read_expr n tab True 0)) (Atom k s # more) = Some (e,rest)"
        show ?thesis by (rule read_trait_call_image[OF trait source[unfolded ts Atom]]; rule child; assumption)
      next
        fix params ret b moved
        assume "e = expr_node (EClosure moved params ret b)"
        then show ?thesis by (rule closure)
      next
        fix op a assume ast: "e = expr_node (EUnOp op a)" and read: "read_expr n tab records unary_precedence more = Some (a,rest)"
        show ?thesis using child[OF read tail] unfolding ast by (auto intro: expression_image_unary)
      next
        fix m input a
        assume mode: "take_mut more = (m,input)" and ast: "e = expr_node (EBorrow m a)"
          and read: "read_expr n tab records unary_precedence input = Some (a,rest)"
        have known: "printed_token_names_known tab (borrow_mode_tokens m)"
          by (rule source_prefix_names_known[OF tail take_mut_source_tokens[OF mode]])
        have input: "list_all (source_token_valid tab) input" using tail unfolding take_mut_source_tokens[OF mode] by simp
        show ?thesis using child[OF read input] unfolding ast by (auto intro: expression_image_borrow[OF _ known])
      qed
    qed
  qed
qed

end

end
