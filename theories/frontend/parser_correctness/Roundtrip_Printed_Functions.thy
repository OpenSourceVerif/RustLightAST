theory Roundtrip_Printed_Functions
  imports Roundtrip_Printed_Blocks Roundtrip_Declaration_Header Roundtrip_Where_Type_Clauses
begin

context begin

lemma scan_generic_function_arguments:
  assumes name: "printed_identifier s" and params: "list_all (parameter_valid tab) ps"
    and generics: "list_all (bare_generic_valid tab) gs"
  shows "lx_scan (5 + bare_generic_header_steps gs + parameter_list_steps ps + n)
      (''fn '' @ s @ bare_generic_header_text gs @ parens (comma_join (map parameter_text ps)) @ rest) a stk =
    lx_scan n rest
      (Group Round (function_parameter_tokens ps) # rev (bare_generic_header_tokens gs) @ Atom NameTok s # Atom NameTok ''fn'' # a) stk"
proof -
  let ?args = "comma_join (map parameter_text ps)"
  let ?rest = "?args @ CHR '')'' # rest"
  let ?outer = "rev (bare_generic_header_tokens gs) @ Atom NameTok s # Atom NameTok ''fn'' # a"
  let ?frame = "(Round, ?outer) # stk"
  let ?remaining = "parameter_list_steps ps + Suc n"
  have fn: "printed_identifier ''fn''"
    by (simp add: printed_identifier_def simple_identifier_def lx_name_start_def lx_name_char_def)
  have edge: "type_prefix_separator (CHR ''('')" "CHR ''('' \<noteq> CHR ''>''"
    by (simp_all add: type_prefix_separator_def)
  have header: "lx_scan (3 + (bare_generic_header_steps gs + Suc ?remaining))
      (''fn '' @ s @ bare_generic_header_text gs @ CHR ''('' # ?rest) a stk =
      lx_scan (Suc ?remaining) (CHR ''('' # ?rest) ?outer stk"
    using scan_named_generic_item[OF _ fn name generics edge, of "[]" Priv "Suc ?remaining" ?rest a stk]
    by (simp add: function_prefix_steps_def function_prefix_tokens_def function_prefix_text_def
         named_item_tokens_def named_item_text_def outer_attribute_tokens_def outer_attribute_list_steps_def del: lx_scan.simps)
  have after_open: "lx_scan (Suc ?remaining) (CHR ''('' # ?rest) ?outer stk =
       lx_scan ?remaining ?rest [] ?frame" by (rule scan_open)
  have arguments: "lx_scan ?remaining ?rest [] ?frame =
        lx_scan (Suc n) (CHR '')'' # rest) (rev (function_parameter_tokens ps)) ?frame"
    using scan_parameter_list[OF params, of "Suc n" rest "[]" "?frame"]
    by (simp only: function_parameter_tokens_def append_Nil2)
  have closing: "lx_scan (Suc n) (CHR '')'' # rest) (rev (function_parameter_tokens ps)) ?frame =
      lx_scan n rest (Group Round (function_parameter_tokens ps) # ?outer) stk"
    by (simp only: scan_close rev_rev_ident)
  have budget: "5 + bare_generic_header_steps gs + parameter_list_steps ps + n =
      3 + (bare_generic_header_steps gs + Suc ?remaining)" by simp
  show ?thesis unfolding budget parens_def enclosure_def
    using trans[OF header trans[OF after_open trans[OF arguments closing]]]
    by (simp only: append_assoc append_Cons append_Nil)
qed

private lemma scan_generic_typed_fn_opening:
  assumes name: "printed_identifier s" and ret: "return_form_valid tab r"
      and params: "list_all (parameter_valid tab) ps"
      and generics: "list_all (bare_generic_valid tab) gs"
      and predicates: "list_all (where_predicate_valid tab) ws"
  shows "lx_scan (7 + bare_generic_header_steps gs + parameter_list_steps ps +
        return_form_steps r + where_clause_steps ws + n)
        (''fn '' @ s @ bare_generic_header_text gs @ parens (comma_join (map parameter_text ps)) @
          return_form_text r @ where_clause_text ws @ '' {'' @ rest) a st =
    lx_scan n rest [] ((Curly, rev (where_clause_tokens ws) @ rev (return_form_tokens r) @
      Group Round (function_parameter_tokens ps) # rev (bare_generic_header_tokens gs) @ Atom NameTok s # Atom NameTok ''fn'' # a) # st)"
proof -
  let ?stack = "Group Round (function_parameter_tokens ps) #
    rev (bare_generic_header_tokens gs) @ Atom NameTok s # Atom NameTok ''fn'' # a"
  let ?tail = "CHR ''{'' # rest"
  let ?aft = "where_clause_text ws @ CHR '' '' # ?tail"
  let ?acc = "rev (return_form_tokens r) @ ?stack"
  let ?wcost = "where_clause_steps ws + Suc (Suc n)"
  have fuel: "7 + bare_generic_header_steps gs + parameter_list_steps ps + return_form_steps r + where_clause_steps ws + n =
      5 + bare_generic_header_steps gs + parameter_list_steps ps + (return_form_steps r + ?wcost)" by simp
  have after_name: "lx_scan (5 + bare_generic_header_steps gs + parameter_list_steps ps + (return_form_steps r + ?wcost))
      (''fn '' @ s @ bare_generic_header_text gs @ parens (comma_join (map parameter_text ps)) @
       return_form_text r @ ?aft) a st =
       lx_scan (return_form_steps r + ?wcost) (return_form_text r @ ?aft) ?stack st"
    by (simp only: append_assoc scan_generic_function_arguments[OF name params generics])
  obtain suffix where after: "?aft = CHR '' '' # suffix" by (cases ws; auto simp: where_clause_text_def)
  have after_ret: "lx_scan (return_form_steps r + ?wcost) (return_form_text r @ ?aft) ?stack st =
      lx_scan ?wcost ?aft ?acc st"
    unfolding after by (rule scan_return_form[OF ret])
  have space: "type_prefix_separator (CHR '' '')" by (simp add: type_prefix_separator_def)
  let ?wacc = "rev (where_clause_tokens ws) @ ?acc"
  have after_where: "lx_scan ?wcost ?aft ?acc st = lx_scan (Suc (Suc n)) (CHR '' '' # ?tail) ?wacc st"
    by (rule scan_where_clause[OF predicates space]; simp)
  have nonspace: "\<not> lx_space (CHR ''{'')" by (simp add: lx_space_def)
  have after_block: "lx_scan (Suc (Suc n)) (CHR '' '' # ?tail) ?wacc st =
       lx_scan n rest [] ((Curly, ?wacc) # st)"
    by (simp only: scan_space[OF nonspace] scan_curly_open)
  show ?thesis unfolding fuel using trans[OF after_name trans[OF after_ret trans[OF after_where after_block]]]
    by (simp only: append_Cons append_Nil append_assoc)
qed

definition generic_printed_body_function_text where
  "generic_printed_body_function_text s gs ps r ws form =
    ''fn '' @ s @ bare_generic_header_text gs @ parens (comma_join (map parameter_text ps)) @ return_form_text r @ where_clause_text ws @ '' '' @ braces (printed_block_content form)"

definition generic_printed_body_function_tokens where
  "generic_printed_body_function_tokens s gs ps r ws form =
    [Atom NameTok ''fn'', Atom NameTok s] @ bare_generic_header_tokens gs @ [Group Round (function_parameter_tokens ps)] @
       return_form_tokens r @ where_clause_tokens ws @ [Group Curly (printed_block_tokens form)]"

definition generic_printed_body_function_steps where
  "generic_printed_body_function_steps gs ps r ws form =
    bare_generic_header_steps gs + parameter_list_steps ps + return_form_steps r + where_clause_steps ws + (if printed_block_content form = [] then 8 else 10 + printed_block_steps form)"

lemma scan_generic_printed_body_function:
  assumes name: "printed_identifier s" and ret: "return_form_valid tab r"
      and valid: "printed_block_valid tab form" and params: "list_all (parameter_valid tab) ps"
      and generics: "list_all (bare_generic_valid tab) gs"
      and predicates: "list_all (where_predicate_valid tab) ws"
  shows "lx_scan (generic_printed_body_function_steps gs ps r ws form + n)
      (generic_printed_body_function_text s gs ps r ws form @ rest) a stk =
    lx_scan n rest (rev (generic_printed_body_function_tokens s gs ps r ws form) @ a) stk"
proof (cases "printed_block_content form = []")
  case True
  have fuel: "bare_generic_header_steps gs + parameter_list_steps ps + return_form_steps r + where_clause_steps ws + 8 + n = 7 + bare_generic_header_steps gs + parameter_list_steps ps + return_form_steps r + where_clause_steps ws + Suc n" by simp
  have clean: "printed_block_tokens form = []" using valid True unfolding printed_block_valid_def by simp
  have scan: "lx_scan (bare_generic_header_steps gs + parameter_list_steps ps + return_form_steps r + where_clause_steps ws + 8 + n) (''fn '' @ s @ bare_generic_header_text gs @ parens (comma_join (map parameter_text ps)) @ return_form_text r @ where_clause_text ws @ '' {}'' @ rest) a stk =
      lx_scan n rest (rev (generic_printed_body_function_tokens s gs ps r ws form) @ a) stk"
    unfolding fuel
    using scan_generic_typed_fn_opening[OF name ret params generics predicates, of "Suc n" "CHR ''}'' # rest" a stk]
    by (simp only: append_Cons append_Nil append_assoc generic_printed_body_function_tokens_def
        clean rev_append rev.simps scan_curly_close)
  show ?thesis using scan True
    by (simp add: generic_printed_body_function_steps_def generic_printed_body_function_text_def braces_def del: lx_scan.simps)
next
  case False
  let ?text = "printed_block_content form"
  let ?steps = "printed_block_steps form"
  let ?head = "''fn '' @ s @ bare_generic_header_text gs @ parens (comma_join (map parameter_text ps)) @ return_form_text r @ where_clause_text ws @ '' {''"
  let ?suffix = "'' }'' @ rest"
  let ?outer = "rev (where_clause_tokens ws) @ rev (return_form_tokens r) @ Group Round (function_parameter_tokens ps) # rev (bare_generic_header_tokens gs) @ Atom NameTok s # Atom NameTok ''fn'' # a"
  let ?frame = "(Curly, ?outer) # stk"
  have space: "\<not> lx_space (hd ?text)" using valid False unfolding printed_block_valid_def by simp
  obtain c cs where start: "?text = c # cs" and space: "\<not> lx_space c"
    using False space by (cases ?text) auto
  have budget: "bare_generic_header_steps gs + parameter_list_steps ps + return_form_steps r + where_clause_steps ws + (10 + ?steps) + n =
        7 + bare_generic_header_steps gs + parameter_list_steps ps + return_form_steps r + where_clause_steps ws + Suc (?steps + Suc (Suc n))" by simp
  have header: "lx_scan (7 + bare_generic_header_steps gs + parameter_list_steps ps + return_form_steps r + where_clause_steps ws + Suc (?steps + Suc (Suc n)))
      (?head @ CHR '' '' # ?text @ ?suffix) a stk =
      lx_scan (Suc (?steps + Suc (Suc n))) (CHR '' '' # ?text @ ?suffix) [] ?frame"
    using scan_generic_typed_fn_opening[OF name ret params generics predicates, of "Suc (?steps + Suc (Suc n))" "CHR '' '' # ?text @ ?suffix" a stk]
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
      lx_scan n rest (rev (generic_printed_body_function_tokens s gs ps r ws form) @ a) stk"
    by (simp only: generic_printed_body_function_tokens_def append_Cons append_Nil rev.simps rev_append append_assoc
      scan_space[OF curly_not_space] scan_curly_close rev_rev_ident)
  show ?thesis
    unfolding generic_printed_body_function_steps_def generic_printed_body_function_text_def braces_def
    using trans[OF header trans[OF gap trans[OF body close]]]
    by (simp only: False if_False budget append_assoc append_Cons append_Nil)
qed

lemma read_generic_signature_at_boundary:
  assumes found: "symbol tab name = Some i" and decl: "decl_name name" and ret: "return_form_valid tab r"
      and params: "list_all (parameter_valid tab) ps"
      and generics: "list_all (bare_generic_valid tab) gs"
      and predicates: "list_all (where_predicate_valid tab) ws"
      and where_fuel: "2 * weight (where_clause_tokens ws) \<le> Suc k"
      and ret_fuel: "2 * weight (return_form_tokens r) \<le> Suc k"
      and params_fuel: "2 * weight (function_parameter_tokens ps) \<le> Suc k"
      and generic_fuel: "2 * weight (bare_generic_header_tokens gs) \<le> Suc k"
      and ending: "(\<exists>b tail. suffix = Group Curly b # tail) \<or> (\<exists>tail. suffix = ty_sym '';'' # tail)"
  shows "read_fn_sig (Suc k) tab (Atom NameTok name # bare_generic_header_tokens gs @
      Group Round (function_parameter_tokens ps) # return_form_tokens r @ where_clause_tokens ws @ suffix) =
    Some (FnSig i (map bare_generic_ast gs) (map parameter_ast ps) (map_option compound_type_ast r)
      (map where_predicate_ast ws),suffix)"
proof -
  have args: "ty_map_options (read_param (Suc k) tab) (ty_csv (function_parameter_tokens ps)) =
      Some (map parameter_ast ps)"
    unfolding function_parameter_tokens_def using params_fuel[unfolded function_parameter_tokens_def]
    by (rule read_parameter_list[OF params])
  have gen: "read_generics (Suc k) tab (bare_generic_header_tokens gs @ Group Round (function_parameter_tokens ps) # more) =
      Some (map bare_generic_ast gs,Group Round (function_parameter_tokens ps) # more)" for more
    by (rule read_bare_generic_header[OF generics generic_fuel]; simp)
  let ?clauses = "where_clause_tokens ws @ suffix"
  have clauses: "read_where (Suc k) tab ?clauses = Some (map where_predicate_ast ws,suffix)"
    by (rule read_where_clause[OF predicates where_fuel]; use ending in \<open>auto simp: where_clause_boundary_def ty_sym_def\<close>)
  have no_arrow: "\<not> ty_starts (Atom PunctTok ''->'') ?clauses"
    using ending by (cases ws; auto simp: where_clause_tokens_def token_name_def ty_sym_def)
  show ?thesis
  proof (cases r)
    case None
    show ?thesis
      unfolding None by (simp add: return_form_tokens_def ty_sym_def read_fn_sig_def gen clauses no_arrow found decl args)
  next
    case (Some t)
    have ty: "compound_type_valid tab t"
      using ret by (simp add: Some return_form_valid_def)
    have budget: "2 * weight (compound_type_tokens t) \<le> Suc k"
      using ret_fuel unfolding Some by (simp add: return_form_tokens_def ty_sym_def; arith)
    have parsed: "read_type (Suc k) tab (compound_type_tokens t @ ?clauses) =
      Some (compound_type_ast t,?clauses)"
    proof (cases ws)
      case Nil
      then show ?thesis using read_compound_type_at_boundary[OF ty budget, of suffix] ending by auto
    next
      case (Cons predicate more)
      with read_compound_type_before_where[OF ty budget, of "where_body_tokens ws @ suffix"]
      show ?thesis by (simp add: where_clause_tokens_def del: read_type.simps)
    qed
    show ?thesis
      unfolding Some by (simp add: return_form_tokens_def ty_sym_def read_fn_sig_def gen clauses found decl args parsed
        del: read_type.simps)
  qed
qed

lemma read_generic_printed_signature:
  assumes found: "symbol tab name = Some i" and decl: "decl_name name" and ret: "return_form_valid tab r"
      and params: "list_all (parameter_valid tab) ps"
      and generics: "list_all (bare_generic_valid tab) gs"
      and predicates: "list_all (where_predicate_valid tab) ws"
      and where_fuel: "2 * weight (where_clause_tokens ws) \<le> Suc k"
      and ret_fuel: "2 * weight (return_form_tokens r) \<le> Suc k"
      and params_fuel: "2 * weight (function_parameter_tokens ps) \<le> Suc k"
      and generic_fuel: "2 * weight (bare_generic_header_tokens gs) \<le> Suc k"
  shows "read_fn_sig (Suc k) tab (Atom NameTok name # bare_generic_header_tokens gs @
      Group Round (function_parameter_tokens ps) # return_form_tokens r @ where_clause_tokens ws @ Group Curly body # rest) =
    Some (FnSig i (map bare_generic_ast gs) (map parameter_ast ps) (map_option compound_type_ast r)
      (map where_predicate_ast ws),Group Curly body # rest)"
  by (rule read_generic_signature_at_boundary[OF found decl ret params generics predicates where_fuel ret_fuel params_fuel generic_fuel]; blast)

lemma read_named_generic_printed_body_function:
  assumes found: "symbol tab name = Some i" and decl: "decl_name name" and ret: "return_form_valid tab r"
      and valid: "printed_block_valid tab form" and params: "list_all (parameter_valid tab) ps"
      and generics: "list_all (bare_generic_valid tab) gs"
      and predicates: "list_all (where_predicate_valid tab) ws"
      and where_fuel: "2 * weight (where_clause_tokens ws) \<le> Suc k"
      and ret_fuel: "2 * weight (return_form_tokens r) \<le> Suc k"
      and params_fuel: "2 * weight (function_parameter_tokens ps) \<le> Suc k"
      and generic_fuel: "2 * weight (bare_generic_header_tokens gs) \<le> Suc k"
  shows "read_item (Suc (Suc k)) tab (generic_printed_body_function_tokens name gs ps r ws form @ rest) =
    Some (IFn (FnDecl [] Priv (FnSig i (map bare_generic_ast gs) (map parameter_ast ps) (map_option compound_type_ast r) (map where_predicate_ast ws)) (printed_block_ast form)), rest)"
proof -
  have fuel: "4 * weight tokens + 4 \<le> expression_fuel tokens" for tokens
    by (simp add: expression_fuel_def ty_fuel_def weight_def algebra_simps)
  have read: "read_rust_block (expression_fuel (printed_block_tokens form)) tab (printed_block_tokens form) =
      Some (printed_block_ast form)"
    using valid fuel[of "printed_block_tokens form"] unfolding printed_block_valid_def by blast
  have signature:
    "read_fn_sig (Suc k) tab (Atom NameTok name # bare_generic_header_tokens gs @
        Group Round (function_parameter_tokens ps) # return_form_tokens r @ where_clause_tokens ws @
        Group Curly (printed_block_tokens form) # rest) =
      Some (FnSig i (map bare_generic_ast gs) (map parameter_ast ps) (map_option compound_type_ast r)
        (map where_predicate_ast ws),Group Curly (printed_block_tokens form) # rest)"
    by (rule read_generic_printed_signature[OF found decl ret params generics predicates where_fuel ret_fuel params_fuel generic_fuel])
  show ?thesis
    by (simp add: generic_printed_body_function_tokens_def take_block_def read_vis_def read_fn_decl_def
        token_name_def Let_def signature read del: read_rust_block.simps)
qed


definition generic_qualified_printed_function_text where
  "generic_qualified_printed_function_text attrs v s gs ps r ws form =
    function_prefix_text attrs v @ generic_printed_body_function_text s gs ps r ws form"

definition generic_qualified_printed_function_tokens where
  "generic_qualified_printed_function_tokens attrs v s gs ps r ws form =
    function_prefix_tokens attrs v @ generic_printed_body_function_tokens s gs ps r ws form"

definition generic_qualified_printed_function_steps where
  "generic_qualified_printed_function_steps attrs v gs ps r ws form =
    function_prefix_steps attrs v + generic_printed_body_function_steps gs ps r ws form"

lemma scan_generic_qualified_printed_function:
  assumes attrs: "list_all attribute_valid attrs" and name: "printed_identifier s"
    and ret: "return_form_valid tab r" and body: "printed_block_valid tab form"
    and params: "list_all (parameter_valid tab) ps" and generics: "list_all (bare_generic_valid tab) gs"
    and predicates: "list_all (where_predicate_valid tab) ws"
  shows "lx_scan (generic_qualified_printed_function_steps attrs v gs ps r ws form + n)
       (generic_qualified_printed_function_text attrs v s gs ps r ws form @ rest) a stk =
    lx_scan n rest (rev (generic_qualified_printed_function_tokens attrs v s gs ps r ws form) @ a) stk"
proof -
  let ?fuel = "generic_printed_body_function_steps gs ps r ws form + n"
  let ?tail = "generic_printed_body_function_text s gs ps r ws form @ rest"
  let ?acc = "rev (function_prefix_tokens attrs v) @ a"
  have starts: "\<exists>cs. ?tail = CHR ''f'' # cs" by (auto simp: generic_printed_body_function_text_def)
  have f: "\<not> lx_space (CHR ''f'')" by (simp add: lx_space_def)
  from starts obtain cs where cs: "?tail = CHR ''f'' # cs" by blast
  have header: "lx_scan (function_prefix_steps attrs v + ?fuel) (function_prefix_text attrs v @ ?tail) a stk =
       lx_scan ?fuel ?tail ?acc stk"
    using scan_function_prefix[OF attrs f, of v ?fuel cs a stk] by (simp only: cs)
  show ?thesis
    using trans[OF header scan_generic_printed_body_function[OF name ret body params generics predicates, of n rest ?acc stk]]
    by (simp only: generic_qualified_printed_function_steps_def generic_qualified_printed_function_text_def generic_qualified_printed_function_tokens_def
        append_assoc add.assoc rev_append)
qed

lemma read_generic_qualified_printed_function:
  assumes attrs: "list_all attribute_valid attrs" and fuel: "length attrs \<le> Suc k"
    and found: "symbol tab name = Some i" and name: "decl_name name"
    and ret: "return_form_valid tab r" and body: "printed_block_valid tab form"
    and params: "list_all (parameter_valid tab) ps" and generics: "list_all (bare_generic_valid tab) gs"
    and predicates: "list_all (where_predicate_valid tab) ws"
    and where_fuel: "2 * weight (where_clause_tokens ws) \<le> Suc k"
    and ret_fuel: "2 * weight (return_form_tokens r) \<le> Suc k"
    and params_fuel: "2 * weight (function_parameter_tokens ps) \<le> Suc k"
    and generic_fuel: "2 * weight (bare_generic_header_tokens gs) \<le> Suc k"
  shows "read_item (Suc (Suc k)) tab (generic_qualified_printed_function_tokens attrs v name gs ps r ws form @ rest) =
    Some (IFn (FnDecl attrs v (FnSig i (map bare_generic_ast gs) (map parameter_ast ps) (map_option compound_type_ast r) (map where_predicate_ast ws)) (printed_block_ast form)), rest)"
proof -
  let ?tokens = "tl (generic_printed_body_function_tokens name gs ps r ws form) @ rest"
  have fn: "generic_printed_body_function_tokens name gs ps r ws form @ rest = Atom NameTok ''fn'' # ?tokens"
    by (simp add: generic_printed_body_function_tokens_def)
  have read: "read_item (Suc (Suc k)) tab (Atom NameTok ''fn'' # ?tokens) =
      Some (IFn (FnDecl [] Priv (FnSig i (map bare_generic_ast gs) (map parameter_ast ps) (map_option compound_type_ast r) (map where_predicate_ast ws)) (printed_block_ast form)), rest)"
    using read_named_generic_printed_body_function[OF found name ret body params generics predicates where_fuel ret_fuel params_fuel generic_fuel, of rest]
    by (simp only: fn)
  show ?thesis
    by (simp only: generic_qualified_printed_function_tokens_def append_assoc fn read_function_with_prefix[OF attrs fuel read])
qed


lemma bare_generic_headers_empty [simp]:
  "bare_generic_header_text [] = []" "bare_generic_header_tokens [] = []" "bare_generic_header_steps [] = 0"
  by (simp_all add: bare_generic_header_text_def bare_generic_header_tokens_def bare_generic_header_steps_def
       angles_def angle_list_prefix_def complete_type_prefix_steps_def)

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

definition qualified_printed_function_text where
  "qualified_printed_function_text attrs v s ps r form =
    function_prefix_text attrs v @ printed_body_function_text s ps r form"

definition qualified_printed_function_tokens where
  "qualified_printed_function_tokens attrs v s ps r form =
    function_prefix_tokens attrs v @ printed_body_function_tokens s ps r form"

definition qualified_printed_function_steps where
  "qualified_printed_function_steps attrs v ps r form =
    function_prefix_steps attrs v + printed_body_function_steps ps r form"

lemma scan_printed_body_function:
  assumes name: "printed_identifier s" and ret: "return_form_valid tab r"
      and valid: "printed_block_valid tab form" and params: "list_all (parameter_valid tab) ps"
  shows "lx_scan (printed_body_function_steps ps r form + n)
      (printed_body_function_text s ps r form @ rest) a stk =
    lx_scan n rest (rev (printed_body_function_tokens s ps r form) @ a) stk"
proof -
  have empty: "list_all (bare_generic_valid tab) []" by simp
  have where_empty: "list_all (where_predicate_valid tab) []" by simp
  show ?thesis using scan_generic_printed_body_function[OF name ret valid params empty where_empty]
    by (simp add: generic_qualified_printed_function_steps_def generic_qualified_printed_function_text_def
      generic_qualified_printed_function_tokens_def generic_printed_body_function_steps_def
      generic_printed_body_function_text_def generic_printed_body_function_tokens_def
      qualified_printed_function_steps_def qualified_printed_function_text_def qualified_printed_function_tokens_def
      printed_body_function_steps_def printed_body_function_text_def printed_body_function_tokens_def
      del: lx_scan.simps read_item.simps)
qed

lemma read_named_printed_body_function:
  assumes found: "symbol tab name = Some i" and decl: "decl_name name" and ret: "return_form_valid tab r"
      and valid: "printed_block_valid tab form" and params: "list_all (parameter_valid tab) ps"
      and ret_fuel: "2 * weight (return_form_tokens r) \<le> Suc k"
      and params_fuel: "2 * weight (function_parameter_tokens ps) \<le> Suc k"
  shows "read_item (Suc (Suc k)) tab (printed_body_function_tokens name ps r form @ rest) =
    Some (IFn (FnDecl [] Priv (FnSig i [] (map parameter_ast ps) (map_option compound_type_ast r) []) (printed_block_ast form)), rest)"
proof -
  have empty: "list_all (bare_generic_valid tab) []" by simp
  have where_empty: "list_all (where_predicate_valid tab) []" by simp
  have generic_fuel: "2 * weight (bare_generic_header_tokens []) \<le> Suc k" by (simp add: bare_generic_header_tokens_def)
  have where_fuel: "2 * weight (where_clause_tokens []) \<le> Suc k" by simp
  show ?thesis using read_named_generic_printed_body_function[OF found decl ret valid params empty where_empty where_fuel ret_fuel params_fuel generic_fuel]
    by (simp add: generic_qualified_printed_function_steps_def generic_qualified_printed_function_text_def
      generic_qualified_printed_function_tokens_def generic_printed_body_function_steps_def
      generic_printed_body_function_text_def generic_printed_body_function_tokens_def
      qualified_printed_function_steps_def qualified_printed_function_text_def qualified_printed_function_tokens_def
      printed_body_function_steps_def printed_body_function_text_def printed_body_function_tokens_def
      del: lx_scan.simps read_item.simps)
qed

lemma scan_qualified_printed_function:
  assumes attrs: "list_all attribute_valid attrs" and name: "printed_identifier s"
    and ret: "return_form_valid tab r" and body: "printed_block_valid tab form"
    and params: "list_all (parameter_valid tab) ps"
  shows "lx_scan (qualified_printed_function_steps attrs v ps r form + n)
       (qualified_printed_function_text attrs v s ps r form @ rest) a stk =
    lx_scan n rest (rev (qualified_printed_function_tokens attrs v s ps r form) @ a) stk"
proof -
  have empty: "list_all (bare_generic_valid tab) []" by simp
  have where_empty: "list_all (where_predicate_valid tab) []" by simp
  show ?thesis using scan_generic_qualified_printed_function[OF attrs name ret body params empty where_empty]
    by (simp add: generic_qualified_printed_function_steps_def generic_qualified_printed_function_text_def
      generic_qualified_printed_function_tokens_def generic_printed_body_function_steps_def
      generic_printed_body_function_text_def generic_printed_body_function_tokens_def
      qualified_printed_function_steps_def qualified_printed_function_text_def qualified_printed_function_tokens_def
      printed_body_function_steps_def printed_body_function_text_def printed_body_function_tokens_def
      del: lx_scan.simps read_item.simps)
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
  have empty: "list_all (bare_generic_valid tab) []" by simp
  have where_empty: "list_all (where_predicate_valid tab) []" by simp
  have generic_fuel: "2 * weight (bare_generic_header_tokens []) \<le> Suc k" by (simp add: bare_generic_header_tokens_def)
  have where_fuel: "2 * weight (where_clause_tokens []) \<le> Suc k" by simp
  show ?thesis using read_generic_qualified_printed_function[OF attrs fuel found name ret body params empty where_empty where_fuel ret_fuel params_fuel generic_fuel]
    by (simp add: generic_qualified_printed_function_steps_def generic_qualified_printed_function_text_def
      generic_qualified_printed_function_tokens_def generic_printed_body_function_steps_def
      generic_printed_body_function_text_def generic_printed_body_function_tokens_def
      qualified_printed_function_steps_def qualified_printed_function_text_def qualified_printed_function_tokens_def
      printed_body_function_steps_def printed_body_function_text_def printed_body_function_tokens_def
      del: lx_scan.simps read_item.simps)
qed

end

end
