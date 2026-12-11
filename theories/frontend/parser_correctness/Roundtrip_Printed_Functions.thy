theory Roundtrip_Printed_Functions
  imports Roundtrip_Printed_Blocks
begin

context begin

definition printed_body_function_text where
  "printed_body_function_text s ps r form =
    ''fn '' @ s @ parens (comma_join (map parameter_text ps)) @ return_form_text r @ '' '' @ braces (printed_block_content form)"

definition printed_body_function_tokens where
  "printed_body_function_tokens s ps r form =
    [Atom NameTok ''fn'', Atom NameTok s, Group Round (function_parameter_tokens ps)] @
       return_form_tokens r @ [Group Curly (printed_block_tokens form)]"

definition printed_body_function_steps where
  "printed_body_function_steps ps r form =
    parameter_list_steps ps + return_form_steps r + (if printed_block_content form = [] then 8 else 10 + printed_block_steps form)"

lemma scan_printed_body_function:
  assumes name: "printed_identifier s" and ret: "return_form_valid tab r"
      and valid: "printed_block_valid tab form" and params: "list_all (parameter_valid tab) ps"
  shows "lx_scan (printed_body_function_steps ps r form + n)
      (printed_body_function_text s ps r form @ rest) a stk =
    lx_scan n rest (rev (printed_body_function_tokens s ps r form) @ a) stk"
proof (cases "printed_block_content form = []")
  case True
  have fuel: "parameter_list_steps ps + return_form_steps r + 8 + n = 7 + parameter_list_steps ps + return_form_steps r + Suc n" by simp
  have clean: "printed_block_tokens form = []" using valid True unfolding printed_block_valid_def by simp
  have scan: "lx_scan (parameter_list_steps ps + return_form_steps r + 8 + n) (''fn '' @ s @ parens (comma_join (map parameter_text ps)) @ return_form_text r @ '' {}'' @ rest) a stk =
      lx_scan n rest (rev (printed_body_function_tokens s ps r form) @ a) stk"
    unfolding fuel
    using scan_typed_fn_opening[OF name ret params, of "Suc n" "CHR ''}'' # rest" a stk]
    by (simp only: append_Cons append_Nil append_assoc printed_body_function_tokens_def
        clean rev_append rev.simps scan_curly_close)
  show ?thesis using scan True
    by (simp add: printed_body_function_steps_def printed_body_function_text_def braces_def del: lx_scan.simps)
next
  case False
  let ?text = "printed_block_content form"
  let ?steps = "printed_block_steps form"
  let ?head = "''fn '' @ s @ parens (comma_join (map parameter_text ps)) @ return_form_text r @ '' {''"
  let ?suffix = "'' }'' @ rest"
  let ?outer = "rev (return_form_tokens r) @ Group Round (function_parameter_tokens ps) # Atom NameTok s # Atom NameTok ''fn'' # a"
  let ?frame = "(Curly, ?outer) # stk"
  have space: "\<not> lx_space (hd ?text)" using valid False unfolding printed_block_valid_def by simp
  obtain c cs where start: "?text = c # cs" and space: "\<not> lx_space c"
    using False space by (cases ?text) auto
  have budget: "parameter_list_steps ps + return_form_steps r + (10 + ?steps) + n =
        7 + parameter_list_steps ps + return_form_steps r + Suc (?steps + Suc (Suc n))" by simp
  have header: "lx_scan (7 + parameter_list_steps ps + return_form_steps r + Suc (?steps + Suc (Suc n)))
      (?head @ CHR '' '' # ?text @ ?suffix) a stk =
      lx_scan (Suc (?steps + Suc (Suc n))) (CHR '' '' # ?text @ ?suffix) [] ?frame"
    using scan_typed_fn_opening[OF name ret params, of "Suc (?steps + Suc (Suc n))" "CHR '' '' # ?text @ ?suffix" a stk]
    by (simp only: append_assoc)
  have gap: "lx_scan (Suc (?steps + Suc (Suc n))) (CHR '' '' # ?text @ ?suffix) [] ?frame =
      lx_scan (?steps + Suc (Suc n)) (?text @ ?suffix) [] ?frame"
    using scan_space[OF space, of "?steps + Suc (Suc n)" "cs @ ?suffix" "[]" "?frame"]
    by (simp only: start append_Cons)
  have lexed: "scans_as ?steps ?text (printed_block_tokens form)"
    using valid unfolding printed_block_valid_def by blast
  have body: "lx_scan (?steps + Suc (Suc n)) (?text @ ?suffix) [] ?frame =
      lx_scan (Suc (Suc n)) ?suffix (rev (printed_block_tokens form)) ?frame"
    using scans[OF lexed space_ending, where s="CHR ''}'' # rest"
        and n="Suc (Suc n)" and a="[]" and st="?frame"]
    by (simp only: append_Cons append_Nil append_Nil2)
  have curly_not_space: "\<not> lx_space (CHR ''}'')" by (simp add: lx_space_def)
  have close: "lx_scan (Suc (Suc n)) ?suffix (rev (printed_block_tokens form)) ?frame =
      lx_scan n rest (rev (printed_body_function_tokens s ps r form) @ a) stk"
    by (simp only: printed_body_function_tokens_def append_Cons append_Nil rev.simps rev_append append_assoc
      scan_space[OF curly_not_space] scan_curly_close rev_rev_ident)
  show ?thesis
    unfolding printed_body_function_steps_def printed_body_function_text_def braces_def
    using trans[OF header trans[OF gap trans[OF body close]]]
    by (simp only: False if_False budget append_assoc append_Cons append_Nil)
qed

lemma read_named_printed_body_function:
  assumes found: "symbol tab name = Some i" and decl: "decl_name name" and ret: "return_form_valid tab r"
      and valid: "printed_block_valid tab form" and params: "list_all (parameter_valid tab) ps"
      and ret_fuel: "2 * weight (return_form_tokens r) \<le> Suc k"
      and params_fuel: "2 * weight (function_parameter_tokens ps) \<le> Suc k"
  shows "read_item (Suc (Suc k)) tab (printed_body_function_tokens name ps r form @ rest) =
    Some (IFn (FnDecl [] Priv (FnSig i [] (map parameter_ast ps) (map_option compound_type_ast r) []) (printed_block_ast form)), rest)"
proof -
  have fuel: "4 * weight tokens + 4 \<le> expression_fuel tokens" for tokens
    by (simp add: expression_fuel_def ty_fuel_def weight_def algebra_simps)
  have read: "read_rust_block (expression_fuel (printed_block_tokens form)) tab (printed_block_tokens form) =
      Some (printed_block_ast form)"
    using valid fuel[of "printed_block_tokens form"] unfolding printed_block_valid_def by blast
  have args: "ty_map_options (read_param (Suc k) tab) (ty_csv (function_parameter_tokens ps)) =
      Some (map parameter_ast ps)"
    unfolding function_parameter_tokens_def using params_fuel[unfolded function_parameter_tokens_def]
    by (rule read_parameter_list[OF params])
  show ?thesis
  proof (cases r)
    case None
    show ?thesis
      unfolding None by (simp add: printed_body_function_tokens_def return_form_tokens_def take_block_def read_vis_def
        token_name_def ty_sym_def read_fn_decl_def read_fn_sig_def read_generics_def read_where_def found decl read
        Let_def args del: read_rust_block.simps)
  next
    case (Some t)
    have ty: "compound_type_valid tab t"
      using ret by (simp add: Some return_form_valid_def)
    have budget: "2 * weight (compound_type_tokens t) \<le> Suc k"
      using ret_fuel unfolding Some by (simp add: return_form_tokens_def ty_sym_def; arith)
    have parsed: "read_type (Suc k) tab (compound_type_tokens t @ Group Curly (printed_block_tokens form) # rest) =
      Some (compound_type_ast t, Group Curly (printed_block_tokens form) # rest)"
      by (rule read_compound_type_at_boundary[OF ty budget]; blast)
    show ?thesis
      unfolding Some by (simp add: printed_body_function_tokens_def return_form_tokens_def take_block_def read_vis_def
        token_name_def ty_sym_def read_fn_decl_def read_fn_sig_def read_generics_def read_where_def found decl read
        Let_def args parsed del: read_type.simps read_rust_block.simps)
  qed
qed


definition qualified_printed_function_text where
  "qualified_printed_function_text attrs v s ps r form =
    function_prefix_text attrs v @ printed_body_function_text s ps r form"

definition qualified_printed_function_tokens where
  "qualified_printed_function_tokens attrs v s ps r form =
    function_prefix_tokens attrs v @ printed_body_function_tokens s ps r form"

definition qualified_printed_function_steps where
  "qualified_printed_function_steps attrs v ps r form =
    function_prefix_steps attrs v + printed_body_function_steps ps r form"

lemma scan_qualified_printed_function:
  assumes attrs: "list_all attribute_valid attrs" and name: "printed_identifier s"
    and ret: "return_form_valid tab r" and body: "printed_block_valid tab form"
    and params: "list_all (parameter_valid tab) ps"
  shows "lx_scan (qualified_printed_function_steps attrs v ps r form + n)
       (qualified_printed_function_text attrs v s ps r form @ rest) a stk =
    lx_scan n rest (rev (qualified_printed_function_tokens attrs v s ps r form) @ a) stk"
proof -
  let ?fuel = "printed_body_function_steps ps r form + n"
  let ?tail = "printed_body_function_text s ps r form @ rest"
  let ?acc = "rev (function_prefix_tokens attrs v) @ a"
  have starts: "\<exists>cs. ?tail = CHR ''f'' # cs" by (auto simp: printed_body_function_text_def)
  have f: "\<not> lx_space (CHR ''f'')" by (simp add: lx_space_def)
  from starts obtain cs where cs: "?tail = CHR ''f'' # cs" by blast
  have header: "lx_scan (function_prefix_steps attrs v + ?fuel) (function_prefix_text attrs v @ ?tail) a stk =
       lx_scan ?fuel ?tail ?acc stk"
    using scan_function_prefix[OF attrs f, of v ?fuel cs a stk] by (simp only: cs)
  show ?thesis
    using trans[OF header scan_printed_body_function[OF name ret body params, of n rest ?acc stk]]
    by (simp only: qualified_printed_function_steps_def qualified_printed_function_text_def qualified_printed_function_tokens_def
        append_assoc add.assoc rev_append)
qed

lemma read_qualified_printed_function:
  assumes attrs: "list_all attribute_valid attrs" and fuel: "length attrs \<le> Suc k"
    and found: "symbol tab name = Some i" and name: "decl_name name"
    and ret: "return_form_valid tab r" and body: "printed_block_valid tab form"
    and params: "list_all (parameter_valid tab) ps"
    and ret_fuel: "2 * weight (return_form_tokens r) \<le> Suc k"
    and params_fuel: "2 * weight (function_parameter_tokens ps) \<le> Suc k"
  shows "read_item (Suc (Suc k)) tab (qualified_printed_function_tokens attrs v name ps r form @ rest) =
    Some (IFn (FnDecl attrs v (FnSig i [] (map parameter_ast ps) (map_option compound_type_ast r) []) (printed_block_ast form)), rest)"
proof -
  let ?tokens = "tl (printed_body_function_tokens name ps r form) @ rest"
  have fn: "printed_body_function_tokens name ps r form @ rest = Atom NameTok ''fn'' # ?tokens"
    by (simp add: printed_body_function_tokens_def)
  have read: "read_item (Suc (Suc k)) tab (Atom NameTok ''fn'' # ?tokens) =
      Some (IFn (FnDecl [] Priv (FnSig i [] (map parameter_ast ps) (map_option compound_type_ast r) []) (printed_block_ast form)), rest)"
    using read_named_printed_body_function[OF found name ret body params ret_fuel params_fuel, of rest]
    by (simp only: fn)
  show ?thesis
    by (simp only: qualified_printed_function_tokens_def append_assoc fn read_function_with_prefix[OF attrs fuel read])
qed

end

end
