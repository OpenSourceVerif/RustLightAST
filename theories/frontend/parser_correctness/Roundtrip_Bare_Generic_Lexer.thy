theory Roundtrip_Bare_Generic_Lexer
  imports Roundtrip_Bare_Generic_Parameters
begin

context begin

definition angle_list_prefix where
  "angle_list_prefix fs =
     (let args = join_type_prefixes fs in
       if fs = [] then args else
       \<lparr>type_prefix_text = CHR ''<'' # type_prefix_text args,
        type_prefix_tokens = ty_sym ''<'' # type_prefix_tokens args,
        type_prefix_steps = Suc (type_prefix_steps args),
        type_closing_count = Suc (type_closing_count args)\<rparr>)"


lemma angle_list_prefix_lexes:
  assumes lexed: "list_all type_prefix_lexes fs" and begins: "list_all type_prefix_has_start fs"
  shows "type_prefix_lexes (angle_list_prefix fs)"
proof (cases fs)
  case Nil
  then show ?thesis by (simp add: angle_list_prefix_def type_prefix_lexes_def del: lx_scan.simps)
next
  case (Cons first more)
  let ?args = "join_type_prefixes fs"
  have nonempty: "fs \<noteq> []" by (simp add: Cons)
  have start: "type_prefix_has_start ?args" by (rule joined_type_prefix_starts[OF begins nonempty])
  obtain c cs where args: "type_prefix_text ?args = c # cs"
    and safe: "c \<noteq> CHR ''<''" "c \<noteq> CHR ''=''"
    using start unfolding type_prefix_has_start_def by blast
  have lex: "type_prefix_lexes ?args" by (rule joined_type_prefix_lexes[OF lexed begins])
  show ?thesis unfolding type_prefix_lexes_def
  proof (intro allI impI)
    fix n sep rest acc st
    assume sep: "type_prefix_separator sep"
    have first: "lx_scan (Suc (type_prefix_steps ?args + n))
        (CHR ''<'' # type_prefix_text ?args @ sep # rest) acc st =
      lx_scan (type_prefix_steps ?args + n) (type_prefix_text ?args @ sep # rest) (ty_sym ''<'' # acc) st"
      unfolding args by (simp only: append_Cons scan_opening_type_angle[OF safe])
    have last: "lx_scan (type_prefix_steps ?args + n) (type_prefix_text ?args @ sep # rest) (ty_sym ''<'' # acc) st =
       lx_scan n (sep # rest) (rev (type_prefix_tokens ?args) @ ty_sym ''<'' # acc) st"
      using lex sep unfolding type_prefix_lexes_def by blast
    let ?prefix = "angle_list_prefix fs"
    show "lx_scan (type_prefix_steps ?prefix + n)
        (type_prefix_text ?prefix @ sep # rest) acc st =
      lx_scan n (sep # rest) (rev (type_prefix_tokens ?prefix) @ acc) st"
      using trans[OF first last] by (simp add: angle_list_prefix_def nonempty Let_def del: lx_scan.simps)
  qed
qed

lemma scan_generic_parameter_colon:
  assumes "\<not> lx_space c"
  shows "lx_scan (Suc (Suc n)) ('': '' @ c # rest) a st =
      lx_scan n (c # rest) (ty_sym '':'' # a) st"
proof -
  have colon: "lx_scan (Suc k) (CHR '':'' # CHR '' '' # s) acc stk =
      lx_scan k (CHR '' '' # s) (ty_sym '':'' # acc) stk" for k s acc stk
    by (subst lx_scan.simps; simp add: lx_next_def lx_space_def lx_name_start_def lx_digit_def
        lx_punctuation_def lx_delim_def ty_sym_def spelling_view_def Let_def del: lx_scan.simps)
  show ?thesis by (simp only: append_Cons append_Nil colon scan_space[OF assms])
qed

private lemma scan_bare_generic:
  assumes valid: "bare_generic_valid tab g"
  shows "type_prefix_lexes (bare_generic_prefix g)" "type_prefix_has_start (bare_generic_prefix g)"
proof -
  show "type_prefix_lexes (bare_generic_prefix g)"
    unfolding type_prefix_lexes_def
  proof (intro allI impI)
    fix n c rest a st
    assume sep: "type_prefix_separator c"
    have count: "1 + n = Suc n" by simp
    show "lx_scan (type_prefix_steps (bare_generic_prefix g) + n) (type_prefix_text (bare_generic_prefix g) @ c # rest) a st =
        lx_scan n (c # rest) (rev (type_prefix_tokens (bare_generic_prefix g)) @ a) st"
    proof (cases g)
      case (WrittenTypeParameter s i bs)
      have name: "printed_identifier s" and bs: "list_all (written_bound_valid tab) bs"
        using valid unfolding WrittenTypeParameter by simp_all
      show ?thesis
      proof (cases "bs = []")
        case True
        then show ?thesis using scan_identifier_at_type_separator[OF name sep, of n rest a st]
          unfolding WrittenTypeParameter
          by (simp add: count Let_def del: lx_scan.simps)
      next
        case False
        let ?text = "type_prefix_text (bounds_prefix bs)"
        let ?fuel = "type_prefix_steps (bounds_prefix bs) + n"
        let ?ts = "type_prefix_tokens (bounds_prefix bs)"
        let ?acc = "Atom NameTok s # a"
        obtain d ds where start: "?text = d # ds" and d: "\<not> lx_space d"
          by (rule bounds_prefix_start[OF bs False])
        have colon: "type_prefix_separator (CHR '':'')" by (simp add: type_prefix_separator_def)
        have first: "lx_scan (Suc (Suc (Suc ?fuel))) (s @ '': '' @ ?text @ c # rest) a st =
            lx_scan (Suc (Suc ?fuel)) ('': '' @ ?text @ c # rest) ?acc st"
          using scan_identifier_at_type_separator[OF name colon, of "Suc (Suc ?fuel)" "CHR '' '' # ?text @ c # rest" a st]
          by (simp only: append_Cons append_Nil)
        have sep_scan: "lx_scan (Suc (Suc ?fuel)) ('': '' @ ?text @ c # rest) ?acc st =
            lx_scan ?fuel (?text @ c # rest) (ty_sym '':'' # ?acc) st"
          unfolding start using scan_generic_parameter_colon[OF d, of ?fuel "ds @ c # rest" ?acc st]
          by (simp only: append_Cons append_Nil)
        have bounds: "lx_scan ?fuel (?text @ c # rest) (ty_sym '':'' # ?acc) st =
            lx_scan n (c # rest) (rev ?ts @ ty_sym '':'' # ?acc) st"
          by (rule scan_bounds_prefix[OF bs sep])
        show ?thesis using trans[OF first trans[OF sep_scan bounds]] unfolding WrittenTypeParameter
          by (simp add: False Let_def numeral_eq_Suc add.assoc append_assoc del: lx_scan.simps)
      qed
    next
      case (WrittenLifetimeParameter s l)
      have name: "printed_identifier s" using valid unfolding WrittenLifetimeParameter
        by (simp add: reference_lifetime_valid_def)
      have boundary: "\<not> lx_name_char c" "c \<noteq> CHR 0x27" "c \<noteq> CHR ''#''"
        using sep by (auto simp: type_prefix_separator_def lx_name_char_def lx_name_start_def lx_digit_def)
      show ?thesis using scan_lifetime_at_boundary[OF name boundary, of n rest a st]
        unfolding WrittenLifetimeParameter
        by (simp only: bare_generic_prefix.simps bound_prefix.simps printed_type_prefix.select_convs
            count rev.simps append_Cons append_Nil)
    qed
  qed
  show "type_prefix_has_start (bare_generic_prefix g)"
  proof (cases g)
    case (WrittenTypeParameter s i bs)
    have name: "printed_identifier s" using valid unfolding WrittenTypeParameter by simp
    obtain c cs where head: "s = c # cs" "\<not> lx_space c" "c \<noteq> CHR ''<''" "c \<noteq> CHR ''=''"
      using name by (cases s; auto simp: printed_identifier_def simple_identifier_def
         lx_name_start_def lx_space_def)
    show ?thesis using head unfolding WrittenTypeParameter type_prefix_has_start_def by (auto simp: Let_def)
  next
    case WrittenLifetimeParameter
    then show ?thesis by (auto simp: type_prefix_has_start_def lx_space_def)
  qed
qed

private lemma bare_generic_prefix_layout:
  "complete_type_prefix_text (angle_list_prefix (map bare_generic_prefix gs)) = bare_generic_header_text gs"
  "complete_type_prefix_tokens (angle_list_prefix (map bare_generic_prefix gs)) = bare_generic_header_tokens gs"
proof -
  let ?args = "join_type_prefixes (map bare_generic_prefix gs)"
  have snoc: "replicate (Suc n) c = replicate n c @ [c]" for n c by (induction n; simp)
  have joined_text: "complete_type_prefix_text ?args = comma_join (map generic_parameter_text gs)"
    by (simp only: complete_joined_type_text map_map comp_def complete_generic_parameter)
  show "complete_type_prefix_text (angle_list_prefix (map bare_generic_prefix gs)) = bare_generic_header_text gs"
    using joined_text[unfolded complete_type_prefix_text_def]
    by (cases "gs = []"; simp add: bare_generic_header_text_def angle_list_prefix_def angles_def
        enclosure_def complete_type_prefix_text_def Let_def snoc append_assoc[symmetric] del: replicate_Suc)
  show "complete_type_prefix_tokens (angle_list_prefix (map bare_generic_prefix gs)) = bare_generic_header_tokens gs"
    by (cases "gs = []"; simp add: bare_generic_header_tokens_def angle_list_prefix_def
        complete_type_prefix_tokens_def Let_def)
qed

definition bare_generic_header_steps where
  "bare_generic_header_steps gs = complete_type_prefix_steps (angle_list_prefix (map bare_generic_prefix gs))"


lemma scan_bare_generic_header:
  assumes valid: "list_all (bare_generic_valid tab) gs"
    and boundary: "type_prefix_separator c" "c \<noteq> CHR ''>''"
  shows "lx_scan (bare_generic_header_steps gs + n) (bare_generic_header_text gs @ c # rest) a st =
     lx_scan n (c # rest) (rev (bare_generic_header_tokens gs) @ a) st"
proof -
  have forms: "list_all type_prefix_lexes (map bare_generic_prefix gs)"
    "list_all type_prefix_has_start (map bare_generic_prefix gs)"
    using valid by (auto simp: list_all_iff intro: scan_bare_generic)
  have lex: "type_prefix_lexes (angle_list_prefix (map bare_generic_prefix gs))"
    by (rule angle_list_prefix_lexes[OF forms])
  show ?thesis unfolding bare_generic_header_steps_def
    using scan_complete_type_prefix[OF lex boundary, of n rest a st] unfolding bare_generic_prefix_layout .
qed

lemma bare_generic_header_width:
  assumes valid: "list_all (bare_generic_valid tab) gs"
  shows "bare_generic_header_steps gs \<le> length (bare_generic_header_text gs)"
proof -
  let ?forms = "map bare_generic_prefix gs"
  have sizes: "type_prefix_steps (bare_generic_prefix g) \<le> length (type_prefix_text (bare_generic_prefix g))"
    if "g \<in> set gs" for g
  proof -
    have valid: "bare_generic_valid tab g" using that valid by (auto simp: list_all_iff)
    show ?thesis
    proof (cases g)
      case (WrittenTypeParameter s i bs)
      have name: "printed_identifier s" and bounds: "list_all (written_bound_valid tab) bs"
        using valid unfolding WrittenTypeParameter by simp_all
      have nonempty: "s \<noteq> []" using name by (auto simp: printed_identifier_def simple_identifier_def)
      have width: "type_prefix_steps (bounds_prefix bs) \<le> length (type_prefix_text (bounds_prefix bs))"
        by (rule bounds_prefix_width[OF bounds])
      show ?thesis using nonempty width unfolding WrittenTypeParameter
        by (cases s; cases "bs = []"; simp add: Let_def; arith)
    next
      case WrittenLifetimeParameter
      then show ?thesis by simp
    qed
  qed
  have names: "list_all (\<lambda>f. type_prefix_steps f \<le> length (type_prefix_text f)) ?forms"
    using sizes by (auto simp: list_all_iff)
  have joined: "type_prefix_steps (join_type_prefixes ?forms) \<le> length (type_prefix_text (join_type_prefixes ?forms))"
    by (rule joined_type_prefix_width[OF names])
  have head: "type_prefix_steps (angle_list_prefix ?forms) \<le> length (type_prefix_text (angle_list_prefix ?forms))"
    using joined by (cases gs; simp add: angle_list_prefix_def Let_def)
  show ?thesis unfolding bare_generic_header_steps_def bare_generic_prefix_layout(1)[symmetric]
    using head closing_angle_count_bound[of "type_closing_count (angle_list_prefix ?forms)"]
    unfolding complete_type_prefix_steps_def complete_type_prefix_text_def by (simp; arith)
qed

lemma bare_generic_header_names:
  assumes valid: "list_all (bare_generic_valid tab) gs"
  shows "printed_token_names_known tab (bare_generic_header_tokens gs)"
proof -
  let ?forms = "map bare_generic_prefix gs"
  have each: "printed_token_names_known tab (type_prefix_tokens (bare_generic_prefix g))"
    if "g \<in> set gs" for g
  proof -
    have g: "bare_generic_valid tab g" using that valid by (auto simp: list_all_iff)
    show ?thesis
    proof (cases g)
      case (WrittenTypeParameter s i bs)
      have bounds: "list_all (written_bound_valid tab) bs"
        using g unfolding WrittenTypeParameter by simp
      have inside: "printed_token_names_known tab (type_prefix_tokens (bounds_prefix bs))"
        using written_bound_list_names[OF bounds] unfolding bounds_prefix_layout(2)[symmetric]
        by (simp add: printed_token_names_known_def complete_type_prefix_tokens_def list_all_append)
      show ?thesis using g inside unfolding WrittenTypeParameter
        by (simp add: Let_def printed_token_names_known_def decl_name_def ty_ident_def ty_sym_def list_all_append)
    next
      case WrittenLifetimeParameter
      then show ?thesis using g by (auto simp: printed_token_names_known_def
          reference_lifetime_valid_def)
    qed
  qed
  have elem: "list_all (\<lambda>f. printed_token_names_known tab (type_prefix_tokens f)) ?forms"
    using each by (auto simp: list_all_iff)
  have names: "printed_token_names_known tab (type_prefix_tokens (angle_list_prefix ?forms))"
    using joined_type_prefix_names[OF elem]
    by (cases gs; auto simp: angle_list_prefix_def Let_def printed_token_names_known_def ty_sym_def)
  show ?thesis using complete_type_prefix_known[OF names] unfolding bare_generic_prefix_layout .
qed

end

end
