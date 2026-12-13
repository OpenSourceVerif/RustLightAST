theory Roundtrip_Local_Functions
  imports Roundtrip_Control_Statements Roundtrip_Items
begin

context begin

lemma read_local_function_statement:
  assumes hdr: "read_fn_sig (ty_fuel (token_name ''fn'' # tokens)) tab tokens = Some (sig,Group Curly body # rest)"
    and body: "read_rust_block fuel tab body = Some local_body"
    and rest: "read_rust_block fuel tab rest = Some (Body ss tail)"
  shows "read_rust_block (Suc fuel) tab (token_name ''fn'' # tokens) =
      Some (Body (SLocalFn (FnDecl [] Priv sig local_body) # ss) tail)"
  by (subst read_rust_block.simps(2);
      simp add: hdr[unfolded token_name_def] body rest token_name_def ty_sym_def take_block_def Let_def
        del: read_rust_block.simps)

lemma read_canonical_local_function_signature:
  fixes form :: printed_block_form and rest :: "lexeme list"
  assumes name: "symbol tab s = Some i" "decl_name s"
    and ret: "return_form_valid tab r" and args: "list_all (parameter_valid tab) ps"
    and generics: "list_all (bare_generic_valid tab) gs" and predicates: "list_all (where_predicate_valid tab) ws"
  defines "tokens \<equiv> generic_printed_body_function_tokens s gs ps r ws form @ rest"
  shows "read_fn_sig (ty_fuel tokens) tab (tl tokens) =
      Some (FnSig i (map bare_generic_ast gs) (map parameter_ast ps) (map_option compound_type_ast r) (map where_predicate_ast ws),
        Group Curly (printed_block_tokens form) # rest)"
proof -
  let ?inside = "function_parameter_tokens ps"
  let ?ret = "return_form_tokens r"
  let ?body = "printed_block_tokens form"
  let ?k = "ty_fuel tokens"
  have measured: "?k = 2 * Suc (weight tokens)" by (simp add: ty_fuel_def weight_def)
  obtain remaining where fuel: "?k = Suc remaining" unfolding measured by (simp add: mult_Suc_right)
  have mass: "weight tokens = 4 + weight (bare_generic_header_tokens gs) + weight ?inside + weight ?ret +
      weight (where_clause_tokens ws) + weight ?body + weight rest"
    unfolding tokens_def generic_printed_body_function_tokens_def
    by (simp only: append_Cons append_Nil weight_append weight_nil_cons group_token_count ty_node_count.simps; arith)
  have budget: "2 * weight ?inside \<le> ?k" "2 * weight ?ret \<le> ?k" "2 * weight (where_clause_tokens ws) \<le> ?k"
    "2 * weight (bare_generic_header_tokens gs) \<le> ?k"
    unfolding measured mass by (simp only: mult_Suc_right add_mult_distrib2; arith)+
  have header: "tl tokens = Atom NameTok s # bare_generic_header_tokens gs @ Group Round ?inside #
      ?ret @ where_clause_tokens ws @ Group Curly ?body # rest"
    unfolding tokens_def generic_printed_body_function_tokens_def
    by (simp only: append_Cons append_Nil append_assoc list.sel)
  show ?thesis
    using read_generic_printed_signature[OF name ret args generics predicates budget(3,2,1,4)[unfolded fuel],
        of ?body rest]
    by (simp only: fuel header)
qed

lemma read_canonical_local_function:
  assumes name: "symbol tab s = Some i" "decl_name s"
    and ret: "return_form_valid tab r" and args: "list_all (parameter_valid tab) ps"
    and generics: "list_all (bare_generic_valid tab) gs" and predicates: "list_all (where_predicate_valid tab) ws"
    and body: "printed_block_valid tab form"
    and budget: "4 * weight (printed_block_tokens form) + 4 \<le> fuel"
    and rest: "read_rust_block fuel tab rest = Some (Body ss tail)"
  shows "read_rust_block (Suc fuel) tab (generic_printed_body_function_tokens s gs ps r ws form @ rest) =
    Some (Body (SLocalFn (FnDecl [] Priv
        (FnSig i (map bare_generic_ast gs) (map parameter_ast ps) (map_option compound_type_ast r) (map where_predicate_ast ws))
          (printed_block_ast form)) # ss) tail)"
proof -
  let ?written = "generic_printed_body_function_tokens s gs ps r ws form @ rest"
  have head: "?written = token_name ''fn'' # tl ?written"
    by (simp add: generic_printed_body_function_tokens_def token_name_def)
  have sign: "read_fn_sig (ty_fuel (token_name ''fn'' # tl ?written)) tab (tl ?written) =
      Some (FnSig i (map bare_generic_ast gs) (map parameter_ast ps) (map_option compound_type_ast r) (map where_predicate_ast ws),
        Group Curly (printed_block_tokens form) # rest)"
    using read_canonical_local_function_signature[OF name ret args generics predicates, of form rest]
    by (simp only: head[symmetric])
  have block: "read_rust_block fuel tab (printed_block_tokens form) = Some (printed_block_ast form)"
    using body budget unfolding printed_block_valid_def by blast
  show ?thesis using read_local_function_statement[OF sign block rest]
    by (simp only: head[symmetric])
qed

definition printed_local_function where
  "printed_local_function s i gs ps r ws form =
     FnDecl [] Priv (FnSig i (map bare_generic_ast gs) (map parameter_ast ps) (map_option compound_type_ast r) (map where_predicate_ast ws))
       (printed_block_ast form)"

definition prepend_local_function where
  "prepend_local_function s i gs ps r ws form remaining =
    \<lparr>printed_block_ast = join_block_statement (SLocalFn (printed_local_function s i gs ps r ws form))
       (printed_block_ast remaining),
     printed_block_content = generic_printed_body_function_text s gs ps r ws form @
       (if printed_block_content remaining = [] then [] else CHR '' '' # printed_block_content remaining),
     printed_block_tokens = generic_printed_body_function_tokens s gs ps r ws form @ printed_block_tokens remaining,
     printed_block_steps = generic_printed_body_function_steps gs ps r ws form + printed_block_steps remaining +
       (if printed_block_content remaining = [] then 0 else 1)\<rparr>"

lemma prepend_local_function_valid:
  assumes name: "printed_identifier s" "decl_name s" "symbol tab s = Some i"
    and params: "list_all (parameter_valid tab) ps" and ret: "return_form_valid tab r"
    and generics: "list_all (bare_generic_valid tab) gs" and predicates: "list_all (where_predicate_valid tab) ws"
    and inside: "printed_block_valid tab form" and remaining: "printed_block_valid tab after"
  shows "printed_block_valid tab (prepend_local_function s i gs ps r ws form after)"
proof -
  let ?fn = "printed_local_function s i gs ps r ws form"
  let ?text = "generic_printed_body_function_text s gs ps r ws form"
  let ?tokens = "generic_printed_body_function_tokens s gs ps r ws form"
  let ?steps = "generic_printed_body_function_steps gs ps r ws form"
  let ?after = "printed_block_content after"
  let ?after_tokens = "printed_block_tokens after"
  let ?after_steps = "printed_block_steps after"
  let ?print = "?text @ (if ?after = [] then [] else CHR '' '' # ?after)"
  let ?fuel = "?steps + ?after_steps + (if ?after = [] then 0 else 1)"
  obtain ss tail where after: "printed_block_ast after = Body ss tail" by (cases "printed_block_ast after"; auto)
  let ?ast = "Body (SLocalFn ?fn # ss) tail"
  let ?item = "FunctionForm [] Priv s i gs ps r ws form"
  have item: "item_form_valid tab ?item" using name params ret generics predicates inside by (simp add: item_name_valid_def)
  have fn: "function_text tab ?fn = ?text"
    using print_item_form[OF item]
    by (simp add: printed_local_function_def generic_qualified_printed_function_text_def function_prefix_text_def)
  let ?rest_texts = "map (statement_text tab) ss @ case_option [] (\<lambda>x. [expression_text tab 0 x]) tail"
  have wrapped: "braces (text_join '' '' ?rest_texts) = braces ?after"
    using print_printed_block[OF remaining] unfolding after by (cases tail; simp)
  have rest_text: "text_join '' '' ?rest_texts = ?after"
    using wrapped unfolding braces_def by (cases "text_join '' '' ?rest_texts = []"; cases "?after = []"; simp)
  have empty: "(?rest_texts = []) = (?after = [])"
    using printed_block_empty[OF remaining] unfolding after by (cases ss; cases tail; simp)
  have printing: "block_text tab ?ast = braces ?print"
    using empty rest_text by (cases tail; simp add: fn)
  have rest_start: "?after = [] \<or> (\<exists>c cs. ?after = c # cs \<and> \<not> lx_space c)"
    using remaining by (cases ?after; auto simp: printed_block_valid_def)
  have rest_scan: "scans_as ?after_steps ?after ?after_tokens" using remaining by (simp add: printed_block_valid_def)
  have lexes: "scans_as ?fuel ?print (?tokens @ ?after_tokens)"
    by (rule scan_after_closed_block[OF scan_generic_printed_body_function[OF name(1) ret inside params generics predicates] rest_scan rest_start])
  have bound: "?steps \<le> length ?text"
    using item_form_fuel[OF item]
    by (simp add: generic_qualified_printed_function_steps_def generic_qualified_printed_function_text_def
        function_prefix_steps_def function_prefix_text_def outer_attribute_steps_def)
  have fuel: "?fuel \<le> length ?print" using bound printed_block_fuel[OF remaining] by (cases "?after = []"; simp)
  have not_empty: "?print \<noteq> []"
    by (simp only: generic_printed_body_function_text_def append_Cons append_Nil list.distinct not_False_eq_True)
  have first: "\<not> lx_space (hd ?print)"
    by (simp add: generic_printed_body_function_text_def lx_space_def)
  have parsed: "read_rust_block n tab (?tokens @ ?after_tokens) = Some ?ast"
    if limit: "4 * weight (?tokens @ ?after_tokens) + 4 \<le> n" for n
  proof -
    obtain k where n: "n = Suc k" using limit by (cases n; auto)
    have mass: "weight ?tokens =
         4 + weight (bare_generic_header_tokens gs) + weight (function_parameter_tokens ps) +
         weight (return_form_tokens r) + weight (where_clause_tokens ws) + weight (printed_block_tokens form)"
      unfolding generic_printed_body_function_tokens_def
      by (simp only: weight_nil_cons weight_append group_token_count ty_node_count.simps; arith)
    have enough: "4 * weight (printed_block_tokens form) + 4 \<le> k" "4 * weight ?after_tokens + 4 \<le> k"
      using limit unfolding n weight_append mass by (simp only: add_mult_distrib2; arith)+
    have rest: "read_rust_block k tab ?after_tokens = Some (Body ss tail)"
      using remaining enough(2) unfolding printed_block_valid_def after by blast
    show ?thesis unfolding n printed_local_function_def
      by (rule read_canonical_local_function[OF name(3,2) ret params generics predicates inside enough(1) rest])
  qed
  let ?f = "prepend_local_function s i gs ps r ws form after"
  have f: "printed_block_ast ?f = ?ast" "printed_block_content ?f = ?print"
    "printed_block_tokens ?f = ?tokens @ ?after_tokens" "printed_block_steps ?f = ?fuel"
    unfolding prepend_local_function_def by (simp_all add: after join_block_statement_def)
  show ?thesis unfolding printed_block_valid_def f if_not_P[OF not_empty]
    using printing parsed lexes fuel first by blast
qed

lemma source_first_local_function:
  assumes read: "read_rust_block fuel tab tokens = Some (Body (SLocalFn fn # ss) tail)"
    and source: "list_all (source_token_valid tab) tokens"
  shows "\<exists>k sig b header payload rest. k < fuel \<and> fn = FnDecl [] Priv sig b \<and>
     read_fn_sig (ty_fuel (token_name ''fn'' # header)) tab header = Some (sig,Group Curly payload # rest) \<and>
     read_rust_block k tab payload = Some b \<and> read_rust_block k tab rest = Some (Body ss tail) \<and>
     list_all (source_token_valid tab) header \<and>
     printed_token_names_known tab [token_name ''fn'']"
  using read source
proof (induction fuel arbitrary: tokens)
  case 0
  then show ?case by (cases tokens; simp)
next
  case (Suc fuel)
  obtain first rest where tokens: "tokens = first # rest"
    using Suc.prems(1) by (cases tokens; auto)
  show ?case
  proof (cases "first = ty_sym '';''")
    case True
    have parsed: "read_rust_block fuel tab rest = Some (Body (SLocalFn fn # ss) tail)"
      using Suc.prems(1) unfolding tokens True
      by (subst (asm) read_rust_block.simps(2); simp add: ty_sym_def Let_def del: read_rust_block.simps)
    have src: "list_all (source_token_valid tab) rest" using Suc.prems(2) unfolding tokens by simp
    show ?thesis using Suc.IH[OF parsed src] by (blast intro: less_SucI)
  next
    case False
    note not_semi = False
    have front: "first = token_name ''fn''"
    proof (rule ccontr)
      assume not_fn: "first \<noteq> token_name ''fn''"
      have only_body: "\<not> (\<forall>ss tail. z \<noteq> Body ss tail)" for z
        by (cases z; simp)
      have only_pair: "\<not> (\<forall>x y. pair \<noteq> (x,y))" for pair
        by (cases pair; simp)
      from Suc.prems(1) show False unfolding tokens
        apply (subst (asm) read_rust_block.simps(2))
        using not_semi not_fn
        by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some Let_def token_name_def ty_sym_def only_body only_pair
            split: blk.splits prod.splits option.splits if_splits del: read_rust_block.simps)
    qed
    have prepend_local_function_eq:
      "(case r of Body xs t \<Rightarrow> Body (SLocalFn x # xs) t) =
        Body (SLocalFn fn # ss) tail \<longleftrightarrow> x = fn \<and> r = Body ss tail" for x r
      by (cases r; simp)
    obtain sig body b suffix local_body where sig: "read_fn_sig (ty_fuel (token_name ''fn'' # rest)) tab rest = Some (sig,body)"
      and split: "take_block body = Some (b,suffix)"
      and parsed: "read_rust_block fuel tab b = Some local_body"
      and remainder: "read_rust_block fuel tab suffix = Some (Body ss tail)"
      and fn: "fn = FnDecl [] Priv sig local_body"
      using Suc.prems(1) unfolding tokens front
      apply (subst (asm) read_rust_block.simps(2))
      by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some Let_def token_name_def ty_sym_def
          prepend_local_function_eq split: prod.splits del: read_rust_block.simps)
    have body: "body = Group Curly b # suffix" using split
      by (cases body; auto simp: take_block_def split: lexeme.splits delim.splits)
    have src: "list_all (source_token_valid tab) rest" using Suc.prems(2) unfolding tokens by simp
    have first: "tokens = [token_name ''fn''] @ rest" by (simp only: tokens front append_Cons append_Nil)
    have known: "printed_token_names_known tab [token_name ''fn'']"
      by (rule source_prefix_names_known[OF Suc.prems(2) first])
    show ?thesis using sig parsed remainder fn src known unfolding body
      by (intro exI[of _ fuel]; blast)
  qed
qed

end

end
