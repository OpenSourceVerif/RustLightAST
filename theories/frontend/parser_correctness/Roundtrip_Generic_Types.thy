theory Roundtrip_Generic_Types
  imports Roundtrip_Generic_Type_Lexer Roundtrip_Reference_Rules Roundtrip_Decimals
begin

datatype type_path_tree =
    ReferenceTypeTree nat "(string \<times> lt) option" mut type_path_tree
  | CallableTypeTree "type_path_tree list" type_path_tree
  | SquareTypeTree "nat option" type_path_tree
  | TupleTypeTree "type_path_tree list" | NeverTypeTree | UnitTypeTree | InferredTypeTree | TypePathTree plain_type_path "type_path_tree list"

context begin

definition reference_lifetime_valid where
  "reference_lifetime_valid tab l =
    (case l of None \<Rightarrow> True | Some (s,a) \<Rightarrow> printed_identifier s \<and>
       read_lifetime tab (Atom NameTok (CHR 0x27 # s)) = Some a \<and> symbol tab s \<noteq> None)"

lemma reference_lifetime_parsed:
  assumes "reference_lifetime_valid tab l" "l = Some (s,a)"
  shows "read_lifetime tab (Atom NameTok (CHR 0x27 # s)) = Some a"
  using assms unfolding reference_lifetime_valid_def by simp

definition reference_lifetime_text where
  "reference_lifetime_text l =
    (case l of None \<Rightarrow> [] | Some (s,a) \<Rightarrow> CHR 0x27 # s @ '' '')"

lemma print_reference_lifetime:
  assumes "reference_lifetime_valid tab l"
  shows "case_option [] (\<lambda>a. lifetime_text tab a @ '' '') (map_option snd l) = reference_lifetime_text l"
proof (cases l)
  case None
  then show ?thesis by (simp add: reference_lifetime_text_def)
next
  case (Some pair)
  obtain s a where pair: "pair = (s,a)" by (cases pair)
  have read: "read_lifetime tab (Atom NameTok (CHR 0x27 # s)) = Some a"
    by (rule reference_lifetime_parsed[OF assms Some[unfolded pair]])
  have rendered: "lifetime_text tab a = CHR 0x27 # s"
    using read by (auto simp: printed_name split: if_splits option.splits)
  show ?thesis unfolding Some pair by (simp add: reference_lifetime_text_def rendered)
qed

definition reference_header_text where
  "reference_header_text l m = reference_lifetime_text l @ mut_text m"

definition reference_header_steps where
  "reference_header_steps l m = (if l = None then 0 else 2) + (if m = Shared then 0 else 2)"

text \<open>In a run of references only the innermost ampersand may carry a lifetime or mutability.
  The counter records the additional shared references printed directly before it.\<close>

fun unprefixed_type_tree where
  "unprefixed_type_tree (ReferenceTypeTree _ _ _ _) = False"
| "unprefixed_type_tree _ = True"

fun reference_run_type where
  "reference_run_type 0 l m t = TyRef (map_option snd l) m t"
| "reference_run_type (Suc k) l m t = TyRef None Shared (reference_run_type k l m t)"

definition reference_run_prefix where
  "reference_run_prefix k l m f =
    \<lparr>type_prefix_text = replicate (Suc k) (CHR ''&'') @ reference_header_text l m @ type_prefix_text f,
     type_prefix_tokens = reference_ampersands (Suc k) @ reference_lifetime_tokens l @ reference_mut_tokens m @ type_prefix_tokens f,
     type_prefix_steps = length (reference_ampersands (Suc k)) + (reference_header_steps l m + type_prefix_steps f),
     type_closing_count = type_closing_count f\<rparr>"

fun square_type_ast where
  "square_type_ast None t = TySlice t"
| "square_type_ast (Some n) t = TyArray t n"

fun square_type_prefix where
  "square_type_prefix None f =
     \<lparr>type_prefix_text = enclosure ''['' '']'' (complete_type_prefix_text f),
       type_prefix_tokens = [Group Square (complete_type_prefix_tokens f)],
       type_prefix_steps = complete_type_prefix_steps f + 2, type_closing_count = 0\<rparr>"
| "square_type_prefix (Some n) f =
     \<lparr>type_prefix_text = enclosure ''['' '']'' (complete_type_prefix_text f @ ''; '' @ decimal_text n),
       type_prefix_tokens = [Group Square (complete_type_prefix_tokens f @ [ty_sym '';'',Atom LiteralTok (decimal_text n)])],
       type_prefix_steps = complete_type_prefix_steps f + 5, type_closing_count = 0\<rparr>"

definition callable_type_prefix where
  "callable_type_prefix fs ret =
    \<lparr>type_prefix_text = ''dyn Fn'' @ parens (comma_join (map complete_type_prefix_text fs)) @ '' -> '' @ type_prefix_text ret,
     type_prefix_tokens = [token_name ''dyn'', token_name ''Fn'',
       Group Round (join_tokens (ty_sym '','') (map complete_type_prefix_tokens fs)), ty_sym ''->''] @ type_prefix_tokens ret,
     type_prefix_steps = 8 + comma_list_steps complete_type_prefix_steps fs + type_prefix_steps ret,
     type_closing_count = type_closing_count ret\<rparr>"

primrec type_path_tree_ast where
  "type_path_tree_ast tab (ReferenceTypeTree k l m t) =
    reference_run_type k l m (type_path_tree_ast tab t)"
| "type_path_tree_ast tab (CallableTypeTree fs ret) =
    TyDynFn (map (type_path_tree_ast tab) fs) (type_path_tree_ast tab ret)"
| "type_path_tree_ast tab (SquareTypeTree len t) = square_type_ast len (type_path_tree_ast tab t)"
| "type_path_tree_ast tab (TupleTypeTree fs) = TyTuple (map (type_path_tree_ast tab) fs)"
| "type_path_tree_ast tab NeverTypeTree = TyNever"
| "type_path_tree_ast tab UnitTypeTree = TyUnit"
| "type_path_tree_ast tab InferredTypeTree = TyInfer"
| "type_path_tree_ast tab (TypePathTree p ts) =
    path_type tab (plain_type_ids p) (map (type_path_tree_ast tab) ts)"

definition tuple_type_prefix where
  "tuple_type_prefix fs = \<lparr>type_prefix_text = tuple_text (map complete_type_prefix_text fs),
    type_prefix_tokens = [Group Round (tuple_argument_tokens (map complete_type_prefix_tokens fs))],
    type_prefix_steps = tuple_scan_steps (map complete_type_prefix_steps fs), type_closing_count = 0\<rparr>"

primrec type_path_tree_prefix where
  "type_path_tree_prefix (ReferenceTypeTree k l m t) =
    reference_run_prefix k l m (type_path_tree_prefix t)"
| "type_path_tree_prefix (CallableTypeTree fs ret) =
    callable_type_prefix (map type_path_tree_prefix fs) (type_path_tree_prefix ret)"
| "type_path_tree_prefix (SquareTypeTree len t) = square_type_prefix len (type_path_tree_prefix t)"
| "type_path_tree_prefix (TupleTypeTree fs) = tuple_type_prefix (map type_path_tree_prefix fs)"
| "type_path_tree_prefix NeverTypeTree = \<lparr>type_prefix_text = ''!'', type_prefix_tokens = [ty_sym ''!''],
     type_prefix_steps = 1, type_closing_count = 0\<rparr>"
| "type_path_tree_prefix UnitTypeTree = \<lparr>type_prefix_text = ''()'', type_prefix_tokens = [Group Round []],
     type_prefix_steps = 2, type_closing_count = 0\<rparr>"
| "type_path_tree_prefix InferredTypeTree = \<lparr>type_prefix_text = ''_'', type_prefix_tokens = [Atom NameTok ''_''],
     type_prefix_steps = 1, type_closing_count = 0\<rparr>"
| "type_path_tree_prefix (TypePathTree p ts) =
    (if ts = [] then type_path_prefix p else generic_type_path_prefix p (map type_path_tree_prefix ts))"

primrec type_path_tree_valid where
  "type_path_tree_valid tab (ReferenceTypeTree k l m t) =
    (reference_lifetime_valid tab l \<and> (m = Mut \<longrightarrow> symbol tab ''mut'' \<noteq> None) \<and>
      (l = None \<and> m = Shared \<longrightarrow> unprefixed_type_tree t) \<and> type_path_tree_valid tab t)"
| "type_path_tree_valid tab (CallableTypeTree fs ret) =
    (symbol tab ''dyn'' \<noteq> None \<and> symbol tab ''Fn'' \<noteq> None \<and>
       list_all (type_path_tree_valid tab) fs \<and> type_path_tree_valid tab ret)"
| "type_path_tree_valid tab (SquareTypeTree len t) = type_path_tree_valid tab t"
| "type_path_tree_valid tab (TupleTypeTree fs) = (fs \<noteq> [] \<and> list_all (type_path_tree_valid tab) fs)"
| "type_path_tree_valid tab NeverTypeTree = True"
| "type_path_tree_valid tab UnitTypeTree = True"
| "type_path_tree_valid tab InferredTypeTree = (symbol tab ''_'' \<noteq> None)"
| "type_path_tree_valid tab (TypePathTree p ts) =
    (plain_path_valid tab p \<and> list_all (type_path_tree_valid tab) ts \<and>
     (ts = [] \<longrightarrow> type_text tab (path_type tab (plain_type_ids p) []) = plain_type_text p))"

private lemma plain_path_layout:
  assumes "plain_path_valid tab p"
  shows "path_text tab (plain_type_ids p) = plain_type_text p"
  using assms by (cases p; simp add: print_relative_written_path print_absolute_written_path)

private lemma printed_path_application:
  assumes "plain_path_valid tab p" "ts \<noteq> []"
  shows "type_text tab (path_type tab (plain_type_ids p) ts) =
      plain_type_text p @ angles (map (type_text tab) ts)"
proof -
  have "type_text tab (path_type tab path ts) =
       path_text tab path @ angles (map (type_text tab) ts)" for path
    using assms(2)
    by (cases ts; simp add: path_type_def named_type_def qualified_type_def Let_def
        split: list.splits if_splits)
  then show ?thesis by (simp only: plain_path_layout[OF assms(1)])
qed

private lemma named_path_start:
  assumes "plain_path_valid tab p"
  obtains c cs where "plain_type_text p = c # cs" "\<not> lx_space c" "c \<noteq> CHR ''<''" "c \<noteq> CHR ''=''"
  using assms
proof (cases p)
  case (PlainRelative names)
  obtain s i ns where names: "names = (s,i) # ns"
    using assms unfolding PlainRelative by (cases names; auto)
  have id: "printed_identifier s" using assms unfolding PlainRelative names by simp
  obtain c cs where s: "s = c # cs"
    and c: "\<not> lx_space c" "c \<noteq> CHR ''<''" "c \<noteq> CHR ''=''"
    using id by (cases s; auto simp: printed_identifier_def simple_identifier_def lx_name_start_def lx_space_def)
  have front: "plain_type_text p = c # (cs @ (if ns = [] then [] else ''::'' @ text_join ''::'' (map fst ns)))"
    by (simp add: PlainRelative names s)
  show thesis by (rule that[OF front c])
next
  case (PlainAbsolute rt names)
  show thesis by (rule that[of "CHR '':''" "CHR '':'' # text_join ''::'' (map fst names)"];
    simp_all add: PlainAbsolute lx_space_def)
qed

private lemma complete_type_piece:
  assumes lex: "type_prefix_lexes f" and start: "type_prefix_has_start f"
  shows "piece_valid complete_type_prefix_steps complete_type_prefix_text complete_type_prefix_tokens f"
proof -
  have piece: "lexes_piece (complete_type_prefix_steps f) (complete_type_prefix_text f) (complete_type_prefix_tokens f)"
    unfolding lexes_piece_def
    by (intro allI impI scan_complete_type_prefix[OF lex]; auto simp: type_prefix_separator_def)
  obtain c cs where front: "type_prefix_text f = c # cs" "\<not> lx_space c"
    using start unfolding type_prefix_has_start_def by blast
  show ?thesis using piece front unfolding piece_valid_def by (simp add: complete_type_prefix_text_def)
qed

private lemma tuple_type_start:
  "\<exists>cs. tuple_text xs = CHR ''('' # cs"
  by (cases xs; cases "tl xs"; simp add: parens_def enclosure_def)

lemma scan_compound_type_semi:
  "lx_scan (Suc n) (CHR '';'' # rest) a st = lx_scan n rest (ty_sym '';'' # a) st"
  by (cases rest; subst lx_scan.simps; simp add: lx_next_def lx_space_def lx_name_start_def lx_digit_def
      lx_punctuation_def lx_delim_def spelling_view_def Let_def ty_sym_def del: lx_scan.simps)

definition scans_type where
  "scans_type steps text ts =
     (\<forall>n c rest a st. c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '']'' \<or> c = CHR ''|'' \<longrightarrow>
       lx_scan (steps + n) (text @ c # rest) a st =
       lx_scan n (c # rest) (rev ts @ a) st)"

lemma scan_type_end:
  assumes "scans_type steps text ts" and
    "c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '']'' \<or> c = CHR ''|''"
  shows "lx_scan (steps + n) (text @ c # rest) a st =
    lx_scan n (c # rest) (rev ts @ a) st"
  using assms unfolding scans_type_def by blast

lemma scan_slice_type:
  assumes inner: "scans_type steps txt ts"
  shows "scans_closed_piece (steps + 2) (enclosure ''['' '']'' txt) [Group Square ts]"
proof -
  let ?txt = "txt"
  let ?ts = "ts"
  let ?f = "steps"
  have square: "CHR '']'' = CHR '' '' \<or> CHR '']'' = CHR '')'' \<or>
      CHR '']'' = CHR '';'' \<or> CHR '']'' = CHR '','' \<or> CHR '']'' = CHR '']'' \<or> CHR '']'' = CHR ''|''" by simp
  show ?thesis unfolding scans_closed_piece_def
  proof (intro allI)
    fix n :: nat and c :: char and s :: string and a :: "lexeme list" and st :: "(delim \<times> lexeme list) list"
    let ?rest = "c # s"
    let ?frame = "(Square,a) # st"
    have body: "lx_scan (?f + Suc n) (?txt @ CHR '']'' # ?rest) [] ?frame =
        lx_scan (Suc n) (CHR '']'' # ?rest) (rev ?ts) ?frame"
      using scan_type_end[OF inner square, of "Suc n" ?rest "[]" ?frame] by (simp only: append_Nil2)
    have fuel: "?f + 2 + n = Suc (?f + Suc n)" by simp
    show "lx_scan (?f + 2 + n) (enclosure ''['' '']'' ?txt @ ?rest) a st =
          lx_scan n ?rest (rev [Group Square ?ts] @ a) st"
      by (simp only: fuel enclosure_def append_assoc append_Cons append_Nil scan_open_square body
           scan_close_square rev_rev_ident rev.simps)
  qed
qed

lemma scan_array_type:
  assumes inner: "scans_type steps txt ts"
  shows "scans_closed_piece (steps + 5) (enclosure ''['' '']'' (txt @ ''; '' @ decimal_text len))
    [Group Square (ts @ [ty_sym '';'',Atom LiteralTok (decimal_text len)])]"
proof -
  let ?txt = "txt"
  let ?ts = "ts"
  let ?f = "steps"
  let ?num = "decimal_text len"
  let ?semi = "ty_sym '';''"
  let ?lit = "Atom LiteralTok ?num"
  have sp: "CHR '';'' = CHR '' '' \<or> CHR '';'' = CHR '')'' \<or>
      CHR '';'' = CHR '';'' \<or> CHR '';'' = CHR '','' \<or> CHR '';'' = CHR '']'' \<or> CHR '';'' = CHR ''|''" by simp
  have sq: "CHR '']'' = CHR '' '' \<or> CHR '']'' = CHR '')'' \<or>
      CHR '']'' = CHR '';'' \<or> CHR '']'' = CHR '','' \<or> CHR '']'' = CHR '']''" by simp
  obtain y ys where digit: "?num = y # ys" "lx_digit y" using decimal_starts_digit[of len] by blast
  have char: "\<not> lx_space y" using digit(2) by (auto simp: lx_digit_def lx_space_def)
  show ?thesis unfolding scans_closed_piece_def
  proof (intro allI)
    fix n :: nat and c :: char and s :: string and a :: "lexeme list" and st :: "(delim \<times> lexeme list) list"
    let ?rest = "c # s"
    let ?finish = "CHR '']'' # ?rest"
    let ?after_semi = "CHR '' '' # ?num @ ?finish"
    let ?frame = "(Square,a) # st"
    let ?n = "Suc (Suc (Suc (Suc n)))"
    have body: "lx_scan (?f + ?n) (?txt @ CHR '';'' # ?after_semi) [] ?frame =
       lx_scan ?n (CHR '';'' # ?after_semi) (rev ?ts) ?frame"
      using scan_type_end[OF inner sp, of ?n ?after_semi "[]" ?frame]
      by (simp only: append_Nil2)
    have size: "lx_scan (Suc (Suc n)) (?num @ ?finish) (?semi # rev ?ts) ?frame =
         lx_scan (Suc n) ?finish (?lit # ?semi # rev ?ts) ?frame"
      by (rule scan_decimal[OF sq])
    have scanned: "lx_scan ?n (CHR '';'' # ?after_semi) (rev ?ts) ?frame =
         lx_scan n ?rest (Group Square (?ts @ [?semi,?lit]) # a) st"
      by (simp only: scan_compound_type_semi digit(1) append_Cons scan_space[OF char]
           size[unfolded digit(1) append_Cons] scan_close_square rev.simps rev_rev_ident append_assoc append_Nil)
    have fuel: "?f + 5 + n = Suc (?f + ?n)" by simp
    show "lx_scan (?f + 5 + n) (enclosure ''['' '']'' (?txt @ ''; '' @ ?num) @ ?rest) a st =
          lx_scan n ?rest (rev [Group Square (?ts @ [?semi,?lit])] @ a) st"
      by (simp only: fuel enclosure_def append_assoc append_Cons append_Nil scan_open_square body scanned rev.simps)
  qed
qed

lemma scan_arrow:
  "lx_scan (Suc n) (''-> '' @ rest) a st =
    lx_scan n (CHR '' '' # rest) (ty_sym ''->'' # a) st"
  by (subst lx_scan.simps; simp add: lx_space_def lx_next_def lx_name_start_def lx_digit_def lx_punctuation_def
      lx_delim_def spelling_view_def Let_def ty_sym_def del: lx_scan.simps)

lemma scan_callable_before:
  assumes args: "list_all (piece_valid_before (CHR '')'') steps render encode) xs"
    and returned: "\<forall>n c rest a st. ending c \<longrightarrow> lx_scan (ret_steps + n) (ret_text @ c # rest) a st =
      lx_scan n (c # rest) (rev ret_tokens @ a) st"
    and start: "\<exists>c cs. ret_text = c # cs \<and> \<not> lx_space c"
  shows "\<forall>n c rest a st. ending c \<longrightarrow>
    lx_scan (8 + comma_list_steps steps xs + ret_steps + n)
       ((''dyn Fn'' @ parens (comma_join (map render xs)) @ '' -> '' @ ret_text) @ c # rest) a st =
    lx_scan n (c # rest)
       (rev ([token_name ''dyn'', token_name ''Fn'', Group Round (join_tokens (ty_sym '','') (map encode xs)),
           ty_sym ''->''] @ ret_tokens) @ a) st"
proof (intro allI impI)
  fix n :: nat and c :: char and rest :: string and a :: "lexeme list" and st :: "(delim \<times> lexeme list) list"
  assume end_char: "ending c"
  obtain d ds where rt: "ret_text = d # ds" and ns: "\<not> lx_space d" using start by blast
  let ?a = "token_name ''Fn'' # token_name ''dyn'' # a"
  let ?body = "comma_join (map render xs)"
  let ?pieces = "join_tokens (ty_sym '','') (map encode xs)"
  let ?after = "ret_text @ c # rest"
  let ?tail = "'' -> '' @ ?after"
  let ?r = "ret_steps + n"
  let ?fuel = "comma_list_steps steps xs + Suc (Suc (Suc (Suc ?r)))"
  let ?done = "Group Round ?pieces # ?a"
  have dyn_name: "printed_identifier ''dyn''" and fn_name: "printed_identifier ''Fn''"
    by (simp_all add: printed_identifier_def simple_identifier_def lx_name_start_def lx_name_char_def)
  have ready: "\<not> lx_space (CHR ''F'')" "\<not> lx_space (CHR ''-'')" by (simp_all add: lx_space_def)
  have dyn: "lx_scan (Suc (Suc (Suc (Suc ?fuel)))) (''dyn Fn'' @ CHR ''('' # ?body @ CHR '')'' # ?tail) a st =
      lx_scan (Suc (Suc ?fuel)) (''Fn'' @ CHR ''('' # ?body @ CHR '')'' # ?tail) (token_name ''dyn'' # a) st"
    using scan_printed_identifier_at_separator[OF dyn_name, of "CHR '' ''" "Suc (Suc (Suc ?fuel))"
        "''Fn'' @ CHR ''('' # ?body @ CHR '')'' # ?tail" a st]
    by (simp only: token_name_def append_Cons append_Nil simp_thms scan_space[OF ready(1)])
  have fn: "lx_scan (Suc (Suc ?fuel)) (''Fn'' @ CHR ''('' # ?body @ CHR '')'' # ?tail) (token_name ''dyn'' # a) st =
      lx_scan ?fuel (?body @ CHR '')'' # ?tail) [] ((Round,?a) # st)"
    using scan_printed_identifier_at_separator[OF fn_name, of "CHR ''(''" "Suc ?fuel" "?body @ CHR '')'' # ?tail"
        "token_name ''dyn'' # a" st]
    by (simp only: token_name_def append_Cons append_Nil simp_thms scan_open)
  have arguments: "lx_scan ?fuel (?body @ CHR '')'' # ?tail) [] ((Round,?a) # st) =
      lx_scan (Suc (Suc (Suc ?r))) ?tail ?done st"
    using scan_comma_list[OF args, of "Suc (Suc (Suc (Suc ?r)))" ?tail "[]" "((Round,?a) # st)"]
    by (simp only: append_Nil2 scan_close rev_rev_ident)
  have mark: "lx_scan (Suc (Suc (Suc ?r))) ?tail ?done st =
      lx_scan ?r ?after (ty_sym ''->'' # ?done) st"
    by (simp only: append_Cons append_Nil scan_space[OF ready(2)]
         scan_arrow[unfolded append_Cons append_Nil] rt scan_space[OF ns])
  have ret: "lx_scan ?r ?after (ty_sym ''->'' # ?done) st =
      lx_scan n (c # rest) (rev ret_tokens @ ty_sym ''->'' # ?done) st"
    using returned end_char by blast
  have fuel: "8 + comma_list_steps steps xs + ret_steps + n = Suc (Suc (Suc (Suc ?fuel)))" by arith
  show "lx_scan (8 + comma_list_steps steps xs + ret_steps + n)
       ((''dyn Fn'' @ parens ?body @ '' -> '' @ ret_text) @ c # rest) a st =
     lx_scan n (c # rest)
       (rev ([token_name ''dyn'', token_name ''Fn'', Group Round ?pieces, ty_sym ''->''] @ ret_tokens) @ a) st"
    using trans[OF dyn trans[OF fn trans[OF arguments trans[OF mark ret]]]]
    by (simp only: fuel parens_def enclosure_def append_assoc append_Cons append_Nil rev_append rev.simps)
qed

lemma unprefixed_type_character_start:
  assumes "type_path_tree_valid tab f" and plain: "unprefixed_type_tree f"
  obtains c cs where "complete_type_prefix_text (type_path_tree_prefix f) = c # cs"
    "\<not> lx_space c" "c \<noteq> CHR ''&''" "c \<noteq> CHR ''=''"
proof (cases f)
  case (SquareTypeTree len child)
  obtain cs where front: "complete_type_prefix_text (type_path_tree_prefix f) = CHR ''['' # cs"
    unfolding SquareTypeTree by (cases len; simp add: complete_type_prefix_text_def enclosure_def)
  show thesis by (rule that[OF front]; simp add: lx_space_def)
next
  case (CallableTypeTree fs ret)
  obtain cs where front: "complete_type_prefix_text (type_path_tree_prefix f) = CHR ''d'' # cs"
    unfolding CallableTypeTree by (simp add: complete_type_prefix_text_def callable_type_prefix_def)
  show thesis by (rule that[OF front]; simp add: lx_space_def)
next
  case (ReferenceTypeTree count l m child)
  then show thesis using plain by simp
next
  case (TupleTypeTree fs)
  obtain cs where front: "tuple_text (map complete_type_prefix_text (map type_path_tree_prefix fs)) = CHR ''('' # cs"
    using tuple_type_start by blast
  show thesis by (rule that[of "CHR ''(''" cs]; simp add: TupleTypeTree tuple_type_prefix_def
       complete_type_prefix_text_def front lx_space_def del: map_map)
next
  case NeverTypeTree
  show thesis by (rule that[of "CHR ''!''" "[]"]; simp add: NeverTypeTree complete_type_prefix_text_def lx_space_def)
next
  case UnitTypeTree
  show thesis by (rule that[of "CHR ''(''" "'')''" ]; simp add: UnitTypeTree complete_type_prefix_text_def lx_space_def)
next
  case InferredTypeTree
  show thesis by (rule that[of "CHR ''_''" "[]"]; simp add: InferredTypeTree complete_type_prefix_text_def lx_space_def)
next
  case (TypePathTree p ts)
  note f = TypePathTree
  have good: "plain_path_valid tab p" using assms(1) unfolding f by simp
  have front: "\<exists>c cs. plain_type_text p = c # cs \<and> \<not> lx_space c \<and> c \<noteq> CHR ''&'' \<and> c \<noteq> CHR ''=''"
  proof (cases p)
    case (PlainRelative names)
    obtain n i ns where head: "names = (n,i) # ns"
      using good unfolding PlainRelative by (cases names; auto)
    have id: "printed_identifier n" using good unfolding PlainRelative head by simp
    obtain c cs where n: "n = c # cs" and letters: "\<not> lx_space c" "c \<noteq> CHR ''&''" "c \<noteq> CHR ''=''"
      using id by (cases n; auto simp: printed_identifier_def simple_identifier_def lx_space_def lx_name_start_def)
    show ?thesis using letters unfolding PlainRelative head n by auto
  next
    case (PlainAbsolute root names)
    then show ?thesis by (auto simp: lx_space_def)
  qed
  obtain c cs where h: "plain_type_text p = c # cs" and h2: "\<not> lx_space c" "c \<noteq> CHR ''&''" "c \<noteq> CHR ''=''"
    using front by blast
  have "\<exists>more. complete_type_prefix_text (type_path_tree_prefix f) = c # more"
    unfolding f by (cases "ts = []"; simp add: complete_type_prefix_text_def type_path_prefix_def generic_type_path_prefix_def h Let_def)
  then obtain more where l: "complete_type_prefix_text (type_path_tree_prefix f) = c # more" by blast
  show thesis by (rule that[OF l h2])
qed

definition scans_type_before where
  "scans_type_before boundary steps txt ts =
    (\<forall>n c rest a st. boundary c \<longrightarrow> lx_scan (steps + n) (txt @ c # rest) a st =
       lx_scan n (c # rest) (rev ts @ a) st)"

lemma scans_with_ampersands_before:
  assumes scanned: "scans_type_before boundary steps txt ts"
    and head: "txt = c # cs" "c \<noteq> CHR ''&''" "c \<noteq> CHR ''=''"
  shows "scans_type_before boundary (length (reference_ampersands k) + steps)
    (replicate k (CHR ''&'') @ txt) (reference_ampersands k @ ts)"
  unfolding scans_type_before_def
proof (intro allI impI)
  fix n :: nat and b :: char and rest :: string and a :: "lexeme list" and st :: "(delim \<times> lexeme list) list"
  assume b: "boundary b"
  have body: "lx_scan (steps + n) (txt @ b # rest) (rev (reference_ampersands k) @ a) st =
     lx_scan n (b # rest) (rev ts @ rev (reference_ampersands k) @ a) st"
    using scanned b unfolding scans_type_before_def by blast
  show "lx_scan (length (reference_ampersands k) + steps + n)
       ((replicate k (CHR ''&'') @ txt) @ b # rest) a st =
     lx_scan n (b # rest) (rev (reference_ampersands k @ ts) @ a) st"
    by (simp only: add.assoc append_assoc head(1) append_Cons rev_append
        scan_reference_run[OF head(2,3)] body[unfolded head(1) append_Cons])
qed

lemma scans_after_reference_prefix:
  assumes token: "\<And>n rest a st. lx_scan (Suc n) (prefix @ CHR '' '' # rest) a st =
      lx_scan n (CHR '' '' # rest) (first # a) st"
    and target: "txt = c # cs" "\<not> lx_space c"
    and body: "scans_type_before boundary steps txt ts"
  shows "scans_type_before boundary (2 + steps) (prefix @ '' '' @ txt) (first # ts)"
  unfolding scans_type_before_def
proof (intro allI impI)
  fix n :: nat and b :: char and rest :: string and a :: "lexeme list" and st :: "(delim \<times> lexeme list) list"
  assume b: "boundary b"
  have scanned: "lx_scan (steps + n) (txt @ b # rest) (first # a) st =
      lx_scan n (b # rest) (rev ts @ first # a) st"
    using body b unfolding scans_type_before_def by blast
  have fuel: "2 + steps + n = Suc (Suc (steps + n))" by simp
  show "lx_scan (2 + steps + n) ((prefix @ '' '' @ txt) @ b # rest) a st =
     lx_scan n (b # rest) (rev (first # ts) @ a) st"
    by (simp only: fuel append_assoc append_Cons append_Nil token target(1) scan_space[OF target(2)]
        scanned[unfolded target(1) append_Cons] rev.simps)
qed

lemma scans_reference_headers_before:
  assumes lifetime: "reference_lifetime_valid tab l" and target: "txt = c # cs" "\<not> lx_space c"
    and body: "scans_type_before boundary steps txt ts"
  shows "scans_type_before boundary (reference_header_steps l m + steps)
    (reference_header_text l m @ txt) (reference_lifetime_tokens l @ reference_mut_tokens m @ ts)"
proof -
  have mut: "scans_type_before boundary ((if m = Shared then 0 else 2) + steps) (mut_text m @ txt) (reference_mut_tokens m @ ts)"
  proof (cases m)
    case Shared
    then show ?thesis using body by simp
  next
    case Mut
    have name: "printed_identifier ''mut''" by (simp add: printed_identifier_def simple_identifier_def lx_name_start_def lx_name_char_def)
    have token: "lx_scan (Suc n) (''mut'' @ CHR '' '' # rest) a st =
        lx_scan n (CHR '' '' # rest) (Atom NameTok ''mut'' # a) st" for n rest a st
      by (rule scan_printed_identifier_at_separator[OF name]; simp)
    show ?thesis unfolding Mut using scans_after_reference_prefix[OF token target body] by simp
  qed
  show ?thesis
  proof (cases l)
    case None
    then show ?thesis using mut
      by (simp add: reference_header_steps_def reference_header_text_def reference_lifetime_text_def reference_lifetime_tokens_def)
  next
    case (Some pair)
    obtain word a where pair: "pair = (word,a)" by (cases pair)
    have word: "printed_identifier word" using lifetime unfolding Some pair reference_lifetime_valid_def by simp
    obtain c cs where first: "mut_text m @ txt = c # cs" "\<not> lx_space c"
      using target by (cases m; auto simp: lx_space_def)
    have token: "lx_scan (Suc n) ((CHR 0x27 # word) @ CHR '' '' # rest) a st =
        lx_scan n (CHR '' '' # rest) (Atom NameTok (CHR 0x27 # word) # a) st" for n rest a st
      using scan_lifetime_before_space[OF word, of n rest a st] by simp
    have prefix: "scans_type_before boundary (2 + ((if m = Shared then 0 else 2) + steps))
      ((CHR 0x27 # word) @ '' '' @ mut_text m @ txt)
      (Atom NameTok (CHR 0x27 # word) # reference_mut_tokens m @ ts)"
      using scans_after_reference_prefix[OF token first mut] by (simp only: append_assoc append_Cons)
    show ?thesis using prefix unfolding Some pair
      by (simp add: reference_header_steps_def reference_header_text_def reference_lifetime_text_def
              reference_lifetime_tokens_def append_assoc)
  qed
qed

lemma type_path_tree_lexes:
  assumes "type_path_tree_valid tab f"
  shows "type_prefix_lexes (type_path_tree_prefix f) \<and> type_prefix_has_start (type_path_tree_prefix f)"
  using assms
proof (induction f)
  case (SquareTypeTree len child)
  let ?x = "type_path_tree_prefix child"
  have lex: "type_prefix_lexes ?x" using SquareTypeTree by simp
  have inner: "scans_type (complete_type_prefix_steps ?x) (complete_type_prefix_text ?x) (complete_type_prefix_tokens ?x)"
    unfolding scans_type_def
    by (intro allI impI scan_complete_type_prefix[OF lex]; auto simp: type_prefix_separator_def)
  have closed: "scans_closed_piece (type_prefix_steps (square_type_prefix len ?x))
      (type_prefix_text (square_type_prefix len ?x)) (type_prefix_tokens (square_type_prefix len ?x))"
    by (cases len; simp only: square_type_prefix.simps printed_type_prefix.select_convs;
        intro scan_slice_type[OF inner] scan_array_type[OF inner])
  have starts: "type_prefix_has_start (square_type_prefix len ?x)"
    by (cases len; simp add: type_prefix_has_start_def enclosure_def lx_space_def)
  show ?case using closed starts
    unfolding type_path_tree_prefix.simps type_prefix_lexes_def scans_closed_piece_def by blast
next
  case (CallableTypeTree fs ret)
  let ?parts = "map type_path_tree_prefix fs"
  let ?ret = "type_path_tree_prefix ret"
  have pieces: "list_all (piece_valid complete_type_prefix_steps complete_type_prefix_text complete_type_prefix_tokens) ?parts"
    using CallableTypeTree.prems CallableTypeTree.IH(1) by (auto simp: list_all_iff intro: complete_type_piece)
  have lex: "type_prefix_lexes ?ret" and first: "\<exists>c cs. type_prefix_text ?ret = c # cs \<and> \<not> lx_space c"
    using CallableTypeTree.prems CallableTypeTree.IH(2) by (auto simp: type_prefix_has_start_def)
  have scan: "type_prefix_lexes (callable_type_prefix ?parts ?ret)"
    unfolding type_prefix_lexes_def callable_type_prefix_def printed_type_prefix.select_convs
    by (rule scan_callable_before[OF pieces lex[unfolded type_prefix_lexes_def] first])
  show ?case using scan by (simp add: type_prefix_has_start_def callable_type_prefix_def lx_space_def)
next
  case (ReferenceTypeTree count l m child)
  let ?f = "type_path_tree_prefix child"
  have lifetime: "reference_lifetime_valid tab l" and valid: "type_path_tree_valid tab child"
    and plain: "l = None \<and> m = Shared \<longrightarrow> unprefixed_type_tree child"
    using ReferenceTypeTree.prems by simp_all
  have inner: "scans_type_before type_prefix_separator (type_prefix_steps ?f) (type_prefix_text ?f) (type_prefix_tokens ?f)"
    and start: "type_prefix_has_start ?f" using ReferenceTypeTree.IH[OF valid]
      unfolding scans_type_before_def type_prefix_lexes_def by blast+
  obtain c cs where front: "type_prefix_text ?f = c # cs" "\<not> lx_space c" "c \<noteq> CHR ''=''"
    using start unfolding type_prefix_has_start_def by blast
  obtain d ds where head: "reference_header_text l m @ type_prefix_text ?f = d # ds"
      "d \<noteq> CHR ''&''" "d \<noteq> CHR ''=''"
  proof (cases "l = None \<and> m = Shared")
    case True
    have unprefixed: "unprefixed_type_tree child" using plain True by simp
    obtain x xs where target: "complete_type_prefix_text ?f = x # xs" "x \<noteq> CHR ''&''"
      by (rule unprefixed_type_character_start[OF valid unprefixed])
    have "c \<noteq> CHR ''&''" using target by (simp add: complete_type_prefix_text_def front)
    then show thesis using True front by (intro that[of c cs]; simp add: reference_header_text_def reference_lifetime_text_def)
  next
    case False
    then show thesis by (cases l; cases m; auto simp: reference_header_text_def reference_lifetime_text_def split: prod.splits intro!: that)
  qed
  note header = scans_reference_headers_before[OF lifetime front(1,2) inner, where m=m]
  have scan: "type_prefix_lexes (reference_run_prefix count l m ?f)"
    using scans_with_ampersands_before[OF header head, where k="Suc count"]
    unfolding type_prefix_lexes_def scans_type_before_def reference_run_prefix_def printed_type_prefix.select_convs .
  have begins: "type_prefix_has_start (reference_run_prefix count l m ?f)"
    by (simp add: reference_run_prefix_def type_prefix_has_start_def lx_space_def)
  show ?case using scan begins by simp
next
  case (TupleTypeTree fs)
  let ?parts = "map type_path_tree_prefix fs"
  have pieces: "list_all (piece_valid complete_type_prefix_steps complete_type_prefix_text complete_type_prefix_tokens) ?parts"
    using TupleTypeTree.prems TupleTypeTree.IH by (auto simp: list_all_iff intro: complete_type_piece)
  have scan: "type_prefix_lexes (tuple_type_prefix ?parts)"
    using scan_tuple_closed_piece[OF pieces]
    unfolding type_prefix_lexes_def scans_closed_piece_def tuple_type_prefix_def
    by (simp only: printed_type_prefix.select_convs; blast)
  obtain cs where front: "tuple_text (map complete_type_prefix_text ?parts) = CHR ''('' # cs"
    using tuple_type_start by blast
  have start: "type_prefix_has_start (tuple_type_prefix ?parts)"
    by (simp add: tuple_type_prefix_def type_prefix_has_start_def front lx_space_def del: map_map)
  show ?case using scan start by simp
next
  case NeverTypeTree
  have scan: "lx_scan (Suc n) (CHR ''!'' # c # rest) a st =
      lx_scan n (c # rest) (ty_sym ''!'' # a) st" if "type_prefix_separator c" for n c rest a st
    using that unfolding type_prefix_separator_def
    by (elim disjE; hypsubst; subst lx_scan.simps;
         simp add: lx_next_def lx_space_def lx_name_start_def lx_digit_def lx_punctuation_def lx_delim_def
            spelling_view_def Let_def ty_sym_def del: lx_scan.simps)
  show ?case by (simp add: type_prefix_lexes_def type_prefix_has_start_def lx_space_def scan del: lx_scan.simps)
next
  case UnitTypeTree
  have closed: "scans_closed_piece 2 ''()'' [Group Round []]"
    using scan_round_closed_piece[of 0 "[]" "[]"] by (simp add: scans_as_def numeral_2_eq_2 del: lx_scan.simps)
  show ?case using closed
    by (simp add: type_prefix_lexes_def type_prefix_has_start_def lx_space_def scans_closed_piece_def
        del: lx_scan.simps; blast)
next
  case InferredTypeTree
  have id: "printed_identifier ''_''"
    by (simp add: printed_identifier_def simple_identifier_def lx_name_char_def lx_name_start_def)
  have lex: "type_prefix_lexes (type_path_tree_prefix InferredTypeTree)"
    unfolding type_prefix_lexes_def
  proof (intro allI impI)
    fix n c rest a st
    assume sep: "type_prefix_separator c"
    show "lx_scan (type_prefix_steps (type_path_tree_prefix InferredTypeTree) + n)
       (type_prefix_text (type_path_tree_prefix InferredTypeTree) @ c # rest) a st =
       lx_scan n (c # rest) (rev (type_prefix_tokens (type_path_tree_prefix InferredTypeTree)) @ a) st"
      using scan_identifier_at_type_separator[OF id sep, of n rest a st] by (simp del: lx_scan.simps)
  qed
  show ?case using lex by (simp add: type_prefix_has_start_def lx_space_def)
next
  case (TypePathTree p ts)
  have valid: "plain_path_valid tab p" and args: "list_all (type_path_tree_valid tab) ts"
    using TypePathTree.prems by simp_all
  obtain c cs where front: "plain_type_text p = c # cs"
    and ready: "\<not> lx_space c" "c \<noteq> CHR ''<''" "c \<noteq> CHR ''=''"
    by (rule named_path_start[OF valid])
  have start: "type_prefix_has_start (type_path_tree_prefix (TypePathTree p ts))"
    using ready by (cases "ts = []"; auto simp: type_prefix_has_start_def generic_type_path_prefix_def
       type_path_prefix_def Let_def front)
  have scan: "type_prefix_lexes (type_path_tree_prefix (TypePathTree p ts))"
  proof (cases "ts = []")
    case True
    show ?thesis using type_path_prefix_lexes[OF valid] by (simp only: type_path_tree_prefix.simps True refl if_True)
  next
    case False
    have all: "list_all type_prefix_lexes (map type_path_tree_prefix ts)"
      "list_all type_prefix_has_start (map type_path_tree_prefix ts)"
      using TypePathTree.IH args by (auto simp: list_all_iff)
    show ?thesis using generic_type_path_prefix_lexes[OF valid all] False by simp
  qed
  show ?case by (rule conjI[OF scan start])
qed

lemma type_path_tree_character_start:
  assumes "type_path_tree_valid tab f"
  obtains c cs where "complete_type_prefix_text (type_path_tree_prefix f) = c # cs" "\<not> lx_space c"
proof -
  obtain c cs where first: "type_prefix_text (type_path_tree_prefix f) = c # cs" "\<not> lx_space c"
    using type_path_tree_lexes[OF assms] unfolding type_prefix_has_start_def by blast
  show thesis by (rule that[of c]; simp add: first complete_type_prefix_text_def)
qed

private lemma print_reference_run:
  assumes valid: "reference_lifetime_valid tab l"
  shows "type_text tab (reference_run_type k l m t) =
    replicate (Suc k) (CHR ''&'') @ reference_header_text l m @ type_text tab t"
  by (induction k; simp only: reference_run_type.simps type_text.simps print_reference_lifetime[OF valid] reference_header_text_def; simp)

lemma print_type_path_tree:
  assumes "type_path_tree_valid tab f"
  shows "type_text tab (type_path_tree_ast tab f) = complete_type_prefix_text (type_path_tree_prefix f)"
  using assms
proof (induction f)
  case (SquareTypeTree len child)
  have layout: "type_text tab (type_path_tree_ast tab child) = complete_type_prefix_text (type_path_tree_prefix child)"
    using SquareTypeTree by simp
  show ?case by (cases len; simp add: layout complete_type_prefix_text_def)
next
  case (CallableTypeTree fs ret)
  have parts: "map (type_text tab) (map (type_path_tree_ast tab) fs) =
         map complete_type_prefix_text (map type_path_tree_prefix fs)"
    using CallableTypeTree.prems CallableTypeTree.IH(1) by (auto simp: map_eq_conv comp_def list_all_iff)
  have result: "type_text tab (type_path_tree_ast tab ret) = complete_type_prefix_text (type_path_tree_prefix ret)"
    using CallableTypeTree.prems CallableTypeTree.IH(2) by simp
  show ?case unfolding type_path_tree_ast.simps type_text.simps parts result
    by (simp add: complete_type_prefix_text_def callable_type_prefix_def)
next
  case (ReferenceTypeTree count l m child)
  have lifetime: "reference_lifetime_valid tab l" and valid: "type_path_tree_valid tab child"
    using ReferenceTypeTree.prems by simp_all
  show ?case unfolding type_path_tree_ast.simps print_reference_run[OF lifetime] ReferenceTypeTree.IH[OF valid]
    by (simp add: reference_run_prefix_def complete_type_prefix_text_def)
next
  case (TupleTypeTree fs)
  have parts: "map (type_text tab) (map (type_path_tree_ast tab) fs) =
         map complete_type_prefix_text (map type_path_tree_prefix fs)"
    using TupleTypeTree by (auto simp: map_eq_conv map_map comp_def list_all_iff)
  show ?case unfolding type_path_tree_ast.simps type_text.simps parts
    by (simp add: complete_type_prefix_text_def tuple_type_prefix_def)
next
  case NeverTypeTree
  show ?case by (simp add: complete_type_prefix_text_def)
next
  case UnitTypeTree
  then show ?case by (simp add: complete_type_prefix_text_def)
next
  case InferredTypeTree
  then show ?case by (simp add: complete_type_prefix_text_def)
next
  case (TypePathTree p ts)
  have valid: "plain_path_valid tab p" and args: "list_all (type_path_tree_valid tab) ts"
    using TypePathTree.prems by simp_all
  show ?case
  proof (cases "ts = []")
    case True
    show ?thesis using TypePathTree.prems by (simp add: True type_path_prefix_def complete_type_prefix_text_def)
  next
    case False
    have args_text: "map (type_text tab) (map (type_path_tree_ast tab) ts) =
         map complete_type_prefix_text (map type_path_tree_prefix ts)"
      using TypePathTree.IH args by (auto simp: map_eq_conv map_map comp_def list_all_iff)
    have printing: "type_text tab (path_type tab (plain_type_ids p) (map (type_path_tree_ast tab) ts)) =
         plain_type_text p @ angles (map (type_text tab) (map (type_path_tree_ast tab) ts))"
      using False by (intro printed_path_application[OF valid]; simp)
    have layout: "complete_type_prefix_text (generic_type_path_prefix p (map type_path_tree_prefix ts)) =
         plain_type_text p @ angles (map complete_type_prefix_text (map type_path_tree_prefix ts))"
      using False by (intro print_generic_path_arguments; simp)
    show ?thesis by (simp only: type_path_tree_ast.simps type_path_tree_prefix.simps False if_False printing args_text layout)
  qed
qed

private lemma opaque_angle_chunk_threshold:
  "opaque_angle_chunk sep k ts \<Longrightarrow> k \<le> j \<Longrightarrow> opaque_angle_chunk sep j ts"
  unfolding opaque_angle_chunk_def by (blast intro: order_trans)

private lemma path_piece_no_angles:
  "list_all (\<lambda>t. ty_angle_delta t = (0,0) \<and> \<not> ty_same_atom t (ty_sym '','')) (plain_type_tokens p)"
proof -
  have "list_all (\<lambda>t. ty_angle_delta t = (0,0) \<and> \<not> ty_same_atom t (ty_sym '','')) (written_path_tokens ns)" for ns
    by (induction ns; simp add: ty_sym_def split: prod.splits)
  then show ?thesis by (cases p; simp add: ty_sym_def)
qed

private lemma path_angles_balanced:
  "balanced_angles (plain_type_tokens p)" "opaque_angle_chunk (ty_sym '','') 0 (plain_type_tokens p)"
proof -
  have "\<And>ts. list_all (\<lambda>t. ty_angle_delta t = (0,0) \<and> \<not> ty_same_atom t (ty_sym '','')) ts \<Longrightarrow>
      balanced_angles ts \<and> opaque_angle_chunk (ty_sym '','') 0 ts"
  proof -
    fix ts
    show "list_all (\<lambda>t. ty_angle_delta t = (0,0) \<and> \<not> ty_same_atom t (ty_sym '','')) ts \<Longrightarrow>
      balanced_angles ts \<and> opaque_angle_chunk (ty_sym '','') 0 ts"
    proof (induction ts)
      case Nil
      then show ?case by (simp add: balanced_angles_def opaque_angle_chunk_def)
    next
      case (Cons t ts)
      have t: "ty_angle_delta t = (0,0)" "\<not> ty_same_atom t (ty_sym '','')" using Cons.prems by simp_all
      have ts: "balanced_angles ts" "opaque_angle_chunk (ty_sym '','') 0 ts"
        using Cons.IH Cons.prems by auto
      have first: "balanced_angles ([t] @ ts)" by (rule balanced_angles_append[OF balanced_angles_with_atom[OF t(1)] ts(1)])
      have second: "opaque_angle_chunk (ty_sym '','') 0 ([t] @ ts)"
        by (intro opaque_angle_chunk_append[OF _ ts(2)] opaque_angle_chunk_with_atom[OF t(1)]; simp add: t(2))
      show ?case using first second by simp
    qed
  qed
  then show "balanced_angles (plain_type_tokens p)" "opaque_angle_chunk (ty_sym '','') 0 (plain_type_tokens p)"
    using path_piece_no_angles by blast+
qed

private lemma generic_argument_join_normalized:
  assumes "list_all balanced_angles ts" and "list_all (opaque_angle_chunk (ty_sym '','') 0) ts"
  shows "balanced_angles (join_tokens (ty_sym '','') ts) \<and>
    opaque_angle_chunk (ty_sym '','') 1 (join_tokens (ty_sym '','') ts)"
  using assms
proof (induction ts)
  case Nil
  then show ?case by (simp add: balanced_angles_def opaque_angle_chunk_def)
next
  case (Cons t ts)
  have first: "balanced_angles t" "opaque_angle_chunk (ty_sym '','') 1 t"
    using Cons.prems by (auto intro: opaque_angle_chunk_threshold)
  have tail: "balanced_angles (join_tokens (ty_sym '','') ts)"
     "opaque_angle_chunk (ty_sym '','') 1 (join_tokens (ty_sym '','') ts)"
    using Cons.IH Cons.prems by auto
  have c: "ty_angle_delta (ty_sym '','') = (0,0)" by (simp add: ty_sym_def)
  have comma: "balanced_angles [ty_sym '','']" by (rule balanced_angles_with_atom[OF c])
  have comma_inside: "opaque_angle_chunk (ty_sym '','') 1 [ty_sym '','']"
    by (rule opaque_angle_chunk_with_atom[OF c]; simp)
  have many: "balanced_angles (t @ [ty_sym '',''] @ join_tokens (ty_sym '','') ts)"
    by (intro balanced_angles_append first comma tail)
  have joined: "opaque_angle_chunk (ty_sym '','') 1 (t @ [ty_sym '',''] @ join_tokens (ty_sym '','') ts)"
    by (intro opaque_angle_chunk_append first comma_inside tail)
  show ?case using first many joined by (cases ts; simp)
qed

definition normalized_tree_tokens where
  "normalized_tree_tokens f = expand_type_tokens (complete_type_prefix_tokens (type_path_tree_prefix f))"

lemma normalized_tree_tokens_simps:
  "normalized_tree_tokens (TypePathTree p []) = plain_type_tokens p"
  "ts \<noteq> [] \<Longrightarrow> normalized_tree_tokens (TypePathTree p ts) =
     normalized_generic_tokens p (map normalized_tree_tokens ts)"
proof -
  have path: "expand_type_tokens (plain_type_tokens p) = plain_type_tokens p"
  proof -
    have "expand_type_tokens (written_path_tokens ns) = written_path_tokens ns" for ns
      by (induction ns; simp add: ty_sym_def)
    then show ?thesis by (cases p; simp add: ty_sym_def)
  qed
  show "normalized_tree_tokens (TypePathTree p []) = plain_type_tokens p"
    by (simp add: normalized_tree_tokens_def complete_type_prefix_tokens_def type_path_prefix_def path)
next
  assume nonempty: "ts \<noteq> []"
  show "normalized_tree_tokens (TypePathTree p ts) = normalized_generic_tokens p (map normalized_tree_tokens ts)"
    unfolding normalized_tree_tokens_def type_path_tree_prefix.simps
    by (simp only: nonempty if_False expand_generic_type_path_prefix map_map comp_def)
qed

private lemma expand_type_join: "expand_type_tokens (join_tokens (ty_sym '','') xs) =
      join_tokens (ty_sym '','') (map expand_type_tokens xs)"
    by (induction xs; simp add: ty_sym_def)

private lemma complete_callable_tokens:
  "complete_type_prefix_tokens (callable_type_prefix fs ret) =
     token_name ''dyn'' # token_name ''Fn'' # Group Round (join_tokens (ty_sym '','') (map complete_type_prefix_tokens fs))
      # ty_sym ''->'' # complete_type_prefix_tokens ret"
  by (simp add: complete_type_prefix_tokens_def callable_type_prefix_def)

private lemma normalized_callable_tokens:
  "normalized_tree_tokens (CallableTypeTree fs ret) =
      token_name ''dyn'' # token_name ''Fn'' # Group Round (join_tokens (ty_sym '','') (map normalized_tree_tokens fs))
        # ty_sym ''->'' # normalized_tree_tokens ret"
proof -
  have head: "expand_type_tokens (token_name ''dyn'' # token_name ''Fn'' # Group Round body # ty_sym ''->'' # more) =
        token_name ''dyn'' # token_name ''Fn'' # Group Round (expand_type_tokens body) #
            ty_sym ''->'' # expand_type_tokens more" for body more
    by (simp add: token_name_def ty_sym_def expand_type_tokens_def)
  show ?thesis unfolding normalized_tree_tokens_def type_path_tree_prefix.simps complete_callable_tokens
    by (simp only: head expand_type_join map_map comp_def)
qed

private lemma normalized_tuple_tokens:
  "normalized_tree_tokens (TupleTypeTree fs) = [Group Round (tuple_argument_tokens (map normalized_tree_tokens fs))]"
proof -
  note joined = expand_type_join
  have tuple: "expand_type_tokens (tuple_argument_tokens xs) = tuple_argument_tokens (map expand_type_tokens xs)" for xs
    unfolding tuple_argument_tokens_def by (simp add: joined split: if_splits; simp add: ty_sym_def)
  show ?thesis unfolding normalized_tree_tokens_def type_path_tree_prefix.simps complete_type_prefix_tokens_def
    tuple_type_prefix_def printed_type_prefix.select_convs closing_angle_tokens.simps append_Nil2
    by (simp only: expand_type_group_token tuple map_map comp_def expand_type_tokens_simps(1))
qed

private lemma reference_prefix_tokens:
  "complete_type_prefix_tokens (reference_run_prefix k l m f) =
    reference_ampersands (Suc k) @ reference_lifetime_tokens l @ reference_mut_tokens m @ complete_type_prefix_tokens f"
  by (simp add: complete_type_prefix_tokens_def reference_run_prefix_def)

private lemma normalized_reference_tokens:
  "normalized_tree_tokens (ReferenceTypeTree k l m child) =
      reference_ampersands (Suc k) @ reference_lifetime_tokens l @ reference_mut_tokens m @ normalized_tree_tokens child"
proof -
  have amps: "expand_type_tokens (reference_ampersands n) = reference_ampersands n" for n
    by (induction n rule: reference_ampersands.induct; simp add: ty_sym_def)
  show ?thesis unfolding normalized_tree_tokens_def type_path_tree_prefix.simps reference_prefix_tokens
    by (cases l; cases m; simp add: reference_lifetime_tokens_def amps split: prod.splits)
qed

lemma normalized_tree_parts:
  assumes "type_path_tree_valid tab f"
  shows "normalized_tree_tokens f \<noteq> [] \<and> balanced_angles (normalized_tree_tokens f) \<and>
    opaque_angle_chunk (ty_sym '','') 0 (normalized_tree_tokens f)"
  using assms
proof (induction f)
  case (SquareTypeTree len child)
  show ?case by (cases len; simp add: normalized_tree_tokens_def complete_type_prefix_tokens_def
      balanced_angles_def opaque_angle_chunk_def ty_sym_def Let_def)
next
  case (CallableTypeTree fs ret)
  have valid: "type_path_tree_valid tab ret" using CallableTypeTree.prems by simp
  show ?case using CallableTypeTree.IH(2)[OF valid]
    by (simp add: normalized_callable_tokens balanced_angles_def opaque_angle_chunk_def token_name_def ty_sym_def Let_def)
next
  case (ReferenceTypeTree count l m child)
  have valid: "type_path_tree_valid tab child" using ReferenceTypeTree.prems by simp
  let ?tail = "reference_lifetime_tokens l @ reference_mut_tokens m @ normalized_tree_tokens child"
  have base: "?tail \<noteq> [] \<and> balanced_angles ?tail \<and> opaque_angle_chunk (ty_sym '','') 0 ?tail"
    using ReferenceTypeTree.IH[OF valid] by (cases l; cases m; simp add: reference_lifetime_tokens_def
        balanced_angles_def opaque_angle_chunk_def ty_sym_def Let_def split: prod.splits)
  have run: "reference_ampersands n @ ?tail \<noteq> [] \<and> balanced_angles (reference_ampersands n @ ?tail) \<and>
        opaque_angle_chunk (ty_sym '','') 0 (reference_ampersands n @ ?tail)" for n
    using base by (induction n rule: reference_ampersands.induct;
        simp add: balanced_angles_def opaque_angle_chunk_def ty_sym_def Let_def)
  then show ?case unfolding normalized_reference_tokens by simp
next
  case (TupleTypeTree fs)
  show ?case by (simp add: normalized_tuple_tokens balanced_angles_def opaque_angle_chunk_def ty_sym_def Let_def)
next
  case NeverTypeTree
  show ?case by (simp add: normalized_tree_tokens_def complete_type_prefix_tokens_def balanced_angles_def opaque_angle_chunk_def ty_sym_def Let_def)
next
  case UnitTypeTree
  then show ?case by (simp add: normalized_tree_tokens_def complete_type_prefix_tokens_def
      balanced_angles_def opaque_angle_chunk_def ty_sym_def Let_def)
next
  case InferredTypeTree
  then show ?case by (simp add: normalized_tree_tokens_def complete_type_prefix_tokens_def
      balanced_angles_def opaque_angle_chunk_def ty_sym_def Let_def)
next
  case (TypePathTree p ts)
  have valid: "plain_path_valid tab p" and args: "list_all (type_path_tree_valid tab) ts"
    using TypePathTree.prems by simp_all
  have relative: "written_path_tokens ns = [] \<longleftrightarrow> ns = []" for ns
    by (cases ns; simp split: prod.splits)
  have path: "plain_type_tokens p \<noteq> []" using valid by (cases p; simp add: relative)
  show ?case
  proof (cases "ts = []")
    case True
    show ?thesis using path_angles_balanced[of p] path
      unfolding True normalized_tree_tokens_simps by blast
  next
    case False
    let ?chunks = "map normalized_tree_tokens ts"
    let ?args = "join_tokens (ty_sym '','') ?chunks"
    have chunks: "list_all balanced_angles ?chunks" "list_all (opaque_angle_chunk (ty_sym '','') 0) ?chunks"
      using TypePathTree.IH args by (auto simp: list_all_iff)
    have body: "balanced_angles ?args" "opaque_angle_chunk (ty_sym '','') 1 ?args"
      using generic_argument_join_normalized[OF chunks] by blast+
    have lt: "\<not> ty_same_atom (ty_sym ''<'') (ty_sym '','')" by (simp add: ty_sym_def)
    have suffix: "balanced_angles (ty_sym ''<'' # ?args @ [ty_sym ''>''])"
      "opaque_angle_chunk (ty_sym '','') 0 (ty_sym ''<'' # ?args @ [ty_sym ''>''])"
      by (rule balanced_angles_bracket[OF body(1)], rule opaque_angle_chunk_bracket[OF body(2) lt])
    show ?thesis unfolding normalized_tree_tokens_simps(2)[OF False] normalized_generic_tokens_def
      using balanced_angles_append[OF path_angles_balanced(1) suffix(1)]
      opaque_angle_chunk_append[OF path_angles_balanced(2) suffix(2)] by simp
  qed
qed

private lemma read_named_type_with_empty_suffix:
  assumes "plain_path_valid tab p"
  shows "read_type (Suc n) tab (plain_type_tokens p) = Some (path_type tab (plain_type_ids p) [],[])"
  using assms
proof (cases p)
  case (PlainRelative names)
  have written: "written_path_names tab names" "names \<noteq> []" using assms unfolding PlainRelative by simp_all
  show ?thesis using read_relative_plain_type[OF written, of "[]" n] unfolding PlainRelative by simp
next
  case (PlainAbsolute root names)
  have written: "written_path_names tab names" "names \<noteq> []" "symbol tab [] = Some root"
    using assms unfolding PlainAbsolute by simp_all
  show ?thesis using read_absolute_plain_type[OF written, where rest="[]" and n=n]
    unfolding PlainAbsolute by simp
qed

primrec type_path_tree_depth where
  "type_path_tree_depth (ReferenceTypeTree k l m t) =
    Suc k + type_path_tree_depth t"
| "type_path_tree_depth (CallableTypeTree fs ret) =
    Suc (max (fold max (map type_path_tree_depth fs) 0) (type_path_tree_depth ret))"
| "type_path_tree_depth (SquareTypeTree len t) = Suc (type_path_tree_depth t)"
| "type_path_tree_depth (TupleTypeTree fs) = Suc (fold max (map type_path_tree_depth fs) 0)"
| "type_path_tree_depth NeverTypeTree = 1"
| "type_path_tree_depth UnitTypeTree = 1"
| "type_path_tree_depth InferredTypeTree = 1"
| "type_path_tree_depth (TypePathTree p ts) = Suc (fold max (map type_path_tree_depth ts) 0)"

private lemma fold_max_ge:
  fixes ns :: "nat list"
  shows "n \<in> set ns \<Longrightarrow> n \<le> fold max ns start"
proof (induction ns arbitrary: start)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  have seed: "acc \<le> fold max ys acc" for ys and acc :: nat
  proof (induction ys arbitrary: acc)
    case Nil
    then show ?case by simp
  next
    case (Cons y ys)
    have first: "acc \<le> max y acc" by simp
    show ?case using order_trans[OF first Cons.IH] by simp
  qed
  show ?case
  proof (cases "n = x")
    case True
    have first: "x \<le> max x start" by simp
    show ?thesis using order_trans[OF first seed] unfolding True by simp
  next
    case False
    have rest: "n \<in> set xs" using Cons.prems False by simp
    show ?thesis using Cons.IH[OF rest, of "max x start"] by simp
  qed
qed

lemma empty_angle_chunk [simp]: "opaque_angle_chunk sep n []"
  unfolding opaque_angle_chunk_def by simp

lemma read_tuple_type:
  assumes components: "ty_map_options (whole (read_type n tab)) (ty_csv args) = Some ts"
    and nonempty: "ts \<noteq> []"
    and singleton: "\<And>t. ts = [t] \<Longrightarrow> ty_parts (ty_sym '','') args \<noteq> [args]"
  shows "read_type (Suc n) tab (Group Round args # rest) = Some (TyTuple ts,rest)"
proof -
  have shape: "(case ts of [] \<Rightarrow> TyUnit
      | [t] \<Rightarrow> if ty_parts (ty_sym '','') args = [args] then t else TyTuple [t]
      | _ \<Rightarrow> TyTuple ts) = TyTuple ts"
    using nonempty singleton by (cases ts; simp split: list.splits)
  show ?thesis by (subst read_type.simps(2); simp only: list.case lexeme.case delim.case components option.map shape)
qed

definition type_tuple_chunks where
  "type_tuple_chunks chunks = chunks @ (if length chunks = 1 then [[]] else [])"

lemma read_type_tuple_arguments:
  assumes valid: "list_all (\<lambda>x. x \<noteq> [] \<and> opaque_angle_chunk (ty_sym '','') 0 x) xs"
    and nonempty: "xs \<noteq> []"
  shows "ty_csv (join_tokens (ty_sym '','') (type_tuple_chunks xs)) = xs"
    and "length xs = 1 \<Longrightarrow>
      ty_parts (ty_sym '','') (join_tokens (ty_sym '','') (type_tuple_chunks xs)) \<noteq>
            [join_tokens (ty_sym '','') (type_tuple_chunks xs)]"
proof -
  let ?comma = "ty_sym '',''"
  have flat: "list_all (opaque_angle_chunk ?comma 0) (type_tuple_chunks xs)" using valid
    unfolding type_tuple_chunks_def by (auto simp: flat_chunk_def list_all_append list_all_iff)
  have chunks: "type_tuple_chunks xs \<noteq> []" using nonempty unfolding type_tuple_chunks_def by simp
  have parsed: "ty_parts ?comma (join_tokens ?comma (type_tuple_chunks xs)) = type_tuple_chunks xs"
    by (rule split_angle_joined_parts[OF flat chunks]; simp add: ty_sym_def)
  have cleaned: "ty_csv (join_tokens ?comma (type_tuple_chunks xs)) =
      (if last (type_tuple_chunks xs) = [] then butlast (type_tuple_chunks xs) else type_tuple_chunks xs)"
    by (simp only: ty_csv_def Let_def parsed)
  show "ty_csv (join_tokens ?comma (type_tuple_chunks xs)) = xs"
  proof (cases "length xs = 1")
    case True
    then show ?thesis unfolding cleaned by (simp add: type_tuple_chunks_def)
  next
    case False
    have "last xs \<in> set xs" by (rule last_in_set[OF nonempty])
    then have "last xs \<noteq> []" using valid unfolding list_all_iff by blast
    then show ?thesis unfolding cleaned using False by (simp add: type_tuple_chunks_def)
  qed
  assume singleton: "length xs = 1"
  have length: "length (type_tuple_chunks xs) = 2" using singleton by (simp add: type_tuple_chunks_def)
  show "ty_parts ?comma (join_tokens ?comma (type_tuple_chunks xs)) \<noteq> [join_tokens ?comma (type_tuple_chunks xs)]"
  proof
    assume eq: "ty_parts ?comma (join_tokens ?comma (type_tuple_chunks xs)) = [join_tokens ?comma (type_tuple_chunks xs)]"
    have "length (type_tuple_chunks xs) = 1" using arg_cong[OF eq[unfolded parsed], where f=length]
      by simp
    with length show False by simp
  qed
qed

lemma tuple_chunks_have_trailing_comma:
  "join_tokens (ty_sym '','') (type_tuple_chunks xs) = tuple_argument_tokens xs"
proof (cases "length xs = 1")
  case True
  then obtain x where x: "xs = [x]" by (cases xs; auto)
  show ?thesis by (simp add: x type_tuple_chunks_def tuple_argument_tokens_def)
next
  case False
  then show ?thesis by (simp add: type_tuple_chunks_def tuple_argument_tokens_def)
qed

fun angle_span :: "lexeme \<Rightarrow> nat \<Rightarrow> lexeme list \<Rightarrow> nat option" where
  "angle_span sep n [] = Some n"
| "angle_span sep n (t # ts) =
     (let (a,b) = ty_angle_delta t in
      if b > n \<or> (n = 0 \<and> ty_same_atom sep t) then None else angle_span sep (n+a-b) ts)"

lemma angle_span_append:
  "angle_span sep n (xs @ ys) = (angle_span sep n xs \<bind> (\<lambda>m. angle_span sep m ys))"
proof (induction xs arbitrary: n)
  case Nil
  show ?case by simp
next
  case (Cons t ts)
  then show ?case by (simp add: Let_def split: prod.splits)
qed

lemma angle_span_shift:
  assumes "angle_span sep n ts = Some m"
  shows "angle_span sep (n+k) ts = Some (m+k)"
  using assms
proof (induction ts arbitrary: n m)
  case Nil
  then show ?case by simp
next
  case (Cons t ts)
  obtain a b where delta: "ty_angle_delta t = (a,b)" by (cases "ty_angle_delta t")
  have allowed: "b \<le> n" "\<not> (n = 0 \<and> ty_same_atom sep t)"
    and child: "angle_span sep (n+a-b) ts = Some m"
    using Cons.prems by (simp_all add: Let_def delta split: if_splits)
  have shifted: "\<not> (b > n+k \<or> (n+k = 0 \<and> ty_same_atom sep t))"
     and depth: "n+k+a-b = (n+a-b)+k"
    using allowed by (auto; arith)+
  show ?case using Cons.IH[OF child] by (simp only: angle_span.simps Let_def delta prod.case shifted if_False depth)
qed

private lemma same_atom_commute:
  "ty_same_atom a b \<longleftrightarrow> ty_same_atom b a"
  by (cases a; cases b; auto)

lemma angle_span_tracks_split:
  assumes "angle_span sep n ts = Some m"
  shows "ty_split_aux sep n a (ts @ rest) = ty_split_aux sep m (rev ts @ a) rest"
  using assms
proof (induction ts arbitrary: n a)
  case Nil
  then show ?case by simp
next
  case (Cons t ts)
  obtain a' b where delta: "ty_angle_delta t = (a',b)" by (cases "ty_angle_delta t")
  have stop': "\<not> (n = 0 \<and> ty_same_atom sep t)" and child: "angle_span sep (n+a'-b) ts = Some m"
    using Cons.prems by (auto simp: Let_def delta split: if_splits)
  have stop: "\<not> (n = 0 \<and> ty_same_atom t sep)" using stop' same_atom_commute[of t sep] by blast
  show ?case using Cons.IH[OF child, of "t # a"]
    by (simp only: append_Cons ty_split_aux.simps(2) stop if_False delta Let_def prod.case rev.simps append_assoc append_Nil)
qed

lemma zero_angle_span_opaque:
  assumes "angle_span sep 0 ts = Some 0"
  shows "opaque_angle_chunk sep 0 ts"
proof (unfold opaque_angle_chunk_def; intro allI impI)
  fix n a rest
  have "angle_span sep n ts = Some n" using angle_span_shift[OF assms, of n] by simp
  then show "ty_split_aux sep n a (ts @ rest) = ty_split_aux sep n (rev ts @ a) rest"
    by (rule angle_span_tracks_split)
qed

lemma ty_take_angles_span:
  assumes "angle_span sep start ys = Some finish"
  shows "ty_take_angles start a (ys @ rest) = ty_take_angles finish (rev ys @ a) rest"
  using assms
proof (induction ys arbitrary: start a)
  case Nil
  then show ?case by simp
next
  case (Cons t ts)
  obtain p q where delta: "ty_angle_delta t = (p,q)" by (cases "ty_angle_delta t")
  have ready: "\<not> q > start" and tail: "angle_span sep (start+p-q) ts = Some finish"
    using Cons.prems by (auto simp: Let_def delta split: if_splits)
  show ?case using Cons.IH[OF tail, of "t # a"]
    by (simp only: append_Cons ty_take_angles.simps(2) Let_def delta prod.case ready if_False rev.simps append_assoc append_Nil)
qed

lemma zero_angle_span_balanced:
  assumes "angle_span sep 0 ts = Some 0"
  shows "balanced_angles ts"
proof (unfold balanced_angles_def; intro allI)
  fix n a rest
  have trace: "angle_span sep n ts = Some n" using angle_span_shift[OF assms, of n] by simp
  show "ty_take_angles n a (ts @ rest) = ty_take_angles n (rev ts @ a) rest"
    by (rule ty_take_angles_span[OF trace])
qed

private lemma split_angle_span_atom:
  assumes safe: "sep \<noteq> ty_sym ''<''" "sep \<noteq> ty_sym ''<<''" "sep \<noteq> ty_sym ''>''" "sep \<noteq> ty_sym ''>>''"
  shows "angle_span sep n (split_angle_atom t) = angle_span sep n [t]"
proof (cases t)
  case (Atom kind word)
  show ?thesis
  proof (cases kind)
    case PunctTok
    have eq: "ty_same_atom sep (Atom PunctTok s) \<longleftrightarrow> sep = Atom PunctTok s" for s
      by (cases sep; auto)
    show ?thesis using safe unfolding Atom PunctTok
      by (auto simp: Let_def ty_sym_def eq; arith)
  qed (simp_all add: Atom)
qed simp

lemma split_angle_span:
  assumes "sep \<noteq> ty_sym ''<''" "sep \<noteq> ty_sym ''<<''" "sep \<noteq> ty_sym ''>''" "sep \<noteq> ty_sym ''>>''"
  shows "angle_span sep n (split_angle_tokens ts) = angle_span sep n ts"
proof (induction ts arbitrary: n)
  case Nil
  show ?case by simp
next
  case (Cons t ts)
  show ?case unfolding split_angle_tokens_simps(2) angle_span_append split_angle_span_atom[OF assms]
    by (simp add: Let_def Cons.IH split: prod.splits)
qed

private lemma map_groups_span:
  "angle_span sep n (map expand_type_groups ts) = angle_span sep n ts"
  by (induction ts arbitrary: n; simp add: Let_def split: prod.splits)

lemma expanded_angle_span:
  assumes "sep \<noteq> ty_sym ''<''" "sep \<noteq> ty_sym ''<<''" "sep \<noteq> ty_sym ''>''" "sep \<noteq> ty_sym ''>>''"
  shows "angle_span sep n (expand_type_tokens ts) = angle_span sep n ts"
  unfolding expand_type_tokens_def split_angle_span[OF assms] map_groups_span ..

lemma chunk_with_brackets:
  assumes "angle_span sep 1 body = Some 1"
    and opener: "\<not> ty_same_atom sep (ty_sym ''<'')"
  shows "angle_span sep 0 (ty_sym ''<'' # body @ [ty_sym ''>'']) = Some 0"
  using assms by (simp add: Let_def ty_sym_def angle_span_append)

private lemma named_path_span:
  assumes none: "sep \<noteq> ty_sym ''::''"
    and punctuation: "\<exists>s. sep = ty_sym s"
  shows "angle_span sep d (plain_type_tokens p) = Some d"
proof -
  obtain s where sep: "sep = ty_sym s" using punctuation by blast
  have ns: "angle_span sep d (written_path_tokens ns) = Some d" for ns
    using none by (induction ns; simp add: sep ty_sym_def Let_def)
  show ?thesis using ns none by (cases p; simp add: Let_def sep ty_sym_def)
qed

private lemma join_at_raised_depth:
  assumes "list_all (\<lambda>ts. angle_span sep 1 ts = Some 1) tss"
    and separator: "ty_angle_delta join = (0,0)"
  shows "angle_span sep 1 (join_tokens join tss) = Some 1"
  using assms(1)
proof (induction tss)
  case Nil
  show ?case by simp
next
  case (Cons ts tss)
  then show ?case by (cases "tss = []"; simp add: angle_span_append Let_def separator)
qed

lemma generic_path_typed_separator:
  assumes "sep \<noteq> ''::''" "sep \<noteq> ''<''" "sep \<noteq> ''<<''" "sep \<noteq> ''>''" "sep \<noteq> ''>>''" "sep \<noteq> ''!''" "sep \<noteq> ''->''" "sep \<noteq> ''&''" "sep \<noteq> ''&&''"
  shows "angle_span (ty_sym sep) 0 (normalized_tree_tokens f) = Some 0"
proof (induction f)
  case (SquareTypeTree len child)
  show ?case by (cases len; simp add: normalized_tree_tokens_def complete_type_prefix_tokens_def ty_sym_def)
next
  case (CallableTypeTree fs ret)
  show ?case using assms CallableTypeTree.IH(2)
    by (simp add: normalized_callable_tokens token_name_def ty_sym_def)
next
  case (ReferenceTypeTree count l m child)
  have amps: "angle_span (ty_sym sep) 0 (reference_ampersands n) = Some 0" for n
    using assms by (induction n rule: reference_ampersands.induct; simp add: ty_sym_def)
  show ?case using ReferenceTypeTree.IH
    unfolding normalized_reference_tokens angle_span_append amps
    by (cases l; cases m; simp add: reference_lifetime_tokens_def angle_span_append[symmetric] ty_sym_def split: prod.splits)
next
  case (TupleTypeTree fs)
  show ?case by (simp add: normalized_tuple_tokens ty_sym_def)
next
  case NeverTypeTree
  show ?case using assms by (simp add: normalized_tree_tokens_def complete_type_prefix_tokens_def ty_sym_def)
next
  case UnitTypeTree
  then show ?case by (simp add: normalized_tree_tokens_def complete_type_prefix_tokens_def ty_sym_def)
next
  case InferredTypeTree
  then show ?case by (simp add: normalized_tree_tokens_def complete_type_prefix_tokens_def ty_sym_def)
next
  case (TypePathTree p ts)
  have name: "angle_span (ty_sym sep) 0 (plain_type_tokens p) = Some 0"
    by (rule named_path_span; simp add: ty_sym_def assms(1))
  show ?case
  proof (cases "ts = []")
    case True
    show ?thesis unfolding True normalized_tree_tokens_simps by (rule name)
  next
    case False
    let ?join = "join_tokens (ty_sym '','') (map normalized_tree_tokens ts)"
    have contains: "list_all (\<lambda>ts. angle_span (ty_sym sep) 1 ts = Some 1) (map normalized_tree_tokens ts)"
      using TypePathTree.IH angle_span_shift[where n=0 and m=0 and k=1, of "ty_sym sep"]
      by (auto simp: list_all_iff)
    have c: "ty_angle_delta (ty_sym '','') = (0,0)" by (simp add: ty_sym_def)
    have inside: "angle_span (ty_sym sep) 1 ?join = Some 1" by (rule join_at_raised_depth[OF contains c])
    have lt: "\<not> ty_same_atom (ty_sym sep) (ty_sym ''<'')" using assms(2) by (simp add: ty_sym_def)
    show ?thesis unfolding normalized_tree_tokens_simps(2)[OF False] normalized_generic_tokens_def
      by (simp only: angle_span_append name Option.bind.simps chunk_with_brackets[OF inside lt])
  qed
qed

lemma complete_type_path_tree_span:
  assumes "sep \<noteq> ''::''" "sep \<noteq> ''<''" "sep \<noteq> ''<<''" "sep \<noteq> ''>''" "sep \<noteq> ''>>''" "sep \<noteq> ''!''" "sep \<noteq> ''->''" "sep \<noteq> ''&''" "sep \<noteq> ''&&''"
  shows "angle_span (ty_sym sep) 0 (complete_type_prefix_tokens (type_path_tree_prefix f)) = Some 0"
proof -
  have eq: "angle_span (ty_sym sep) 0 (normalized_tree_tokens f) =
      angle_span (ty_sym sep) 0 (complete_type_prefix_tokens (type_path_tree_prefix f))"
    unfolding normalized_tree_tokens_def by (rule expanded_angle_span; simp add: ty_sym_def assms)
  show ?thesis using generic_path_typed_separator[OF assms, of f] unfolding eq .
qed

lemma flat_chunk_angle_span:
  assumes flat: "flat_chunk sep ts"
  shows "angle_span sep n ts = Some n"
using flat
proof (induction ts)
  case Nil
  show ?case by simp
next
  case (Cons t ts)
  have t: "ty_angle_delta t = (0,0)" "\<not> ty_same_atom t sep"
    and rest: "flat_chunk sep ts" using Cons.prems unfolding flat_chunk_def by simp_all
  have none: "\<not> ty_same_atom sep t" using t(2) by (cases t; cases sep; auto)
  show ?case using Cons.IH[OF rest] by (simp add: Let_def t(1) none)
qed

lemma flat_chunk_angle_opaque:
  "flat_chunk sep ts \<Longrightarrow> opaque_angle_chunk sep 0 ts"
  by (intro zero_angle_span_opaque flat_chunk_angle_span)

lemma read_slice_type:
  assumes "ty_parts (ty_sym '';'') args = [ts]"
      "whole (read_type n tab) ts = Some t"
  shows "read_type (Suc n) tab (Group Square args # rest) = Some (TySlice t,rest)"
  by (subst read_type.simps(2); simp only: list.case lexeme.case delim.case assms option.map)

lemma read_array_type:
  assumes "ty_parts (ty_sym '';'') args = [ts, [Atom LiteralTok digits]]"
      "whole (read_type n tab) ts = Some t"
      "decode_integer digits = Some (int count,None)"
  shows "read_type (Suc n) tab (Group Square args # rest) = Some (TyArray t count,rest)"
  by (subst read_type.simps(2); simp only: list.case lexeme.case lex_kind.case delim.case
      assms Option.bind.simps prod.case refl if_True nat_int)

lemma type_path_tree_reference_target:
  assumes "type_path_tree_valid tab f"
  shows "starts_reference_target tab (complete_type_prefix_tokens (type_path_tree_prefix f) @ rest)"
proof (cases f)
  case (SquareTypeTree len child)
  show ?thesis unfolding SquareTypeTree by (cases len; simp add: complete_type_prefix_tokens_def)
next
  case (CallableTypeTree fs ret)
  show ?thesis unfolding CallableTypeTree by (simp add: complete_callable_tokens token_name_def)
next
  case (ReferenceTypeTree count l m child)
  show ?thesis unfolding ReferenceTypeTree
    by (cases count; simp add: reference_prefix_tokens ty_sym_def)
next
  case (TupleTypeTree fs)
  then show ?thesis by (simp add: tuple_type_prefix_def complete_type_prefix_tokens_def)
next
  case NeverTypeTree
  then show ?thesis by (simp add: complete_type_prefix_tokens_def ty_sym_def)
next
  case UnitTypeTree
  then show ?thesis by (simp add: complete_type_prefix_tokens_def)
next
  case InferredTypeTree
  then show ?thesis by (simp add: complete_type_prefix_tokens_def)
next
  case (TypePathTree p ts)
  note f = TypePathTree
  have p: "plain_path_valid tab p" using assms unfolding f by simp
  have source: "starts_reference_target tab (plain_type_tokens p @ tail)" for tail
  proof (cases p)
    case (PlainRelative ns)
    obtain s i more where ns: "ns = (s,i) # more" using p unfolding PlainRelative by (cases ns; auto)
    have id: "ty_ident s" "printed_identifier s"
      using p unfolding PlainRelative ns by (simp_all add: written_path_names_def)
    have name: "s \<noteq> ''mut''" using id(1) by (simp add: ty_ident_def)
    have starts: "s = [] \<or> hd s \<noteq> CHR 0x27" using id(2)
      by (cases s; auto simp: printed_identifier_def simple_identifier_def lx_name_start_def)
    have "read_lifetime tab (Atom NameTok s) = None" using starts
      by (cases s; simp add: read_lifetime.simps)
    then show ?thesis unfolding PlainRelative ns by (simp add: name)
  next
    case (PlainAbsolute root ns)
    then show ?thesis by (simp add: ty_sym_def)
  qed
  show ?thesis unfolding f
    using source by (cases "ts = []"; simp add: complete_type_prefix_tokens_def type_path_prefix_def
       generic_type_path_prefix_def Let_def append_assoc del: closing_angle_tokens.simps)
qed

lemma tuple_tokens_not_visibility:
  assumes nonempty: "ts \<noteq> []"
  shows "tuple_argument_tokens ts \<noteq> [token_name ''crate'']"
proof -
  let ?chunks = "type_tuple_chunks ts"
  let ?args = "join_tokens (ty_sym '','') ?chunks"
  have chunks: "1 < length ?chunks"
    using nonempty by (cases ts; cases "tl ts"; simp add: type_tuple_chunks_def)
  have punct: "ty_sym '','' \<in> set ?args"
  proof -
    obtain first second more where shape: "?chunks = first # second # more"
      using chunks by (cases ?chunks; cases "tl ?chunks"; auto)
    show ?thesis unfolding shape by simp
  qed
  have separate: "?args \<noteq> [token_name ''crate'']"
    using punct by (auto simp: ty_sym_def token_name_def)
  show ?thesis using separate unfolding tuple_chunks_have_trailing_comma .
qed

lemma type_path_tree_token_front:
  assumes "type_path_tree_valid tab f" and plain: "unprefixed_type_tree f"
  obtains first rest where "complete_type_prefix_tokens (type_path_tree_prefix f) = first # rest"
    "(\<exists>body. first = Group Square body) \<or> (\<exists>xs. first = Group Round xs \<and> xs \<noteq> [token_name ''crate'']) \<or> first = Atom NameTok ''_'' \<or> first = token_name ''dyn'' \<or> first = ty_sym ''!'' \<or> first = ty_sym ''::'' \<or> (\<exists>s. first = Atom NameTok s \<and> ty_ident s)"
proof (cases f)
  case (SquareTypeTree len child)
  obtain body where front: "complete_type_prefix_tokens (type_path_tree_prefix f) = [Group Square body]"
    unfolding SquareTypeTree by (cases len; simp add: complete_type_prefix_tokens_def)
  show thesis by (rule that[OF front]; simp)
next
  case (CallableTypeTree fs ret)
  obtain rest where front: "complete_type_prefix_tokens (type_path_tree_prefix f) = token_name ''dyn'' # rest"
    unfolding CallableTypeTree by (simp add: complete_callable_tokens)
  show thesis by (rule that[OF front]; simp)
next
  case (ReferenceTypeTree count l m child)
  then show thesis using plain by simp
next
  case (TupleTypeTree fs)
  let ?parts = "map complete_type_prefix_tokens (map type_path_tree_prefix fs)"
  have ne: "?parts \<noteq> []" using assms unfolding TupleTypeTree by simp
  show thesis by (rule that[of "Group Round (tuple_argument_tokens ?parts)" "[]"];
      simp add: TupleTypeTree tuple_tokens_not_visibility[OF ne] complete_type_prefix_tokens_def tuple_type_prefix_def del: map_map)
next
  case NeverTypeTree
  show thesis by (rule that[of "ty_sym ''!''" "[]"]; simp add: NeverTypeTree complete_type_prefix_tokens_def)
next
  case UnitTypeTree
  show thesis by (rule that[of "Group Round []" "[]"]; simp add: UnitTypeTree complete_type_prefix_tokens_def)
next
  case InferredTypeTree
  show thesis by (rule that[of "Atom NameTok ''_''" "[]"]; simp add: InferredTypeTree complete_type_prefix_tokens_def)
next
  case (TypePathTree p ts)
  note f = TypePathTree
  have p: "plain_path_valid tab p" using assms unfolding f by simp
  obtain first rest where base: "plain_type_tokens p = first # rest"
    and head: "(\<exists>body. first = Group Square body) \<or> (\<exists>xs. first = Group Round xs \<and> xs \<noteq> [token_name ''crate'']) \<or> first = Atom NameTok ''_'' \<or> first = token_name ''dyn'' \<or> first = ty_sym ''!'' \<or> first = ty_sym ''::'' \<or> (\<exists>s. first = Atom NameTok s \<and> ty_ident s)"
  proof (cases p)
    case (PlainAbsolute root names)
    then show thesis using that by auto
  next
    case (PlainRelative names)
    obtain s i more where names: "names = (s,i) # more" and word: "ty_ident s"
      using p unfolding PlainRelative by (cases names; auto simp: written_path_names_def split: prod.splits)
    show thesis by (rule that[of "Atom NameTok s" "tl (plain_type_tokens p)"]; simp add: PlainRelative names word)
  qed
  have token: "\<exists>tail. complete_type_prefix_tokens (type_path_tree_prefix f) = first # tail"
    unfolding f by (cases "ts = []"; simp add: complete_type_prefix_tokens_def type_path_prefix_def
       generic_type_path_prefix_def Let_def base)
  then obtain tail where "complete_type_prefix_tokens (type_path_tree_prefix f) = first # tail" by blast
  then show thesis using head by (rule that)
qed

lemma whole_type_after_expanding:
  "whole (read_type n tab) (expand_type_tokens ts) = whole (read_type n tab) ts"
  unfolding whole_def read_type_expands_angles
  by (cases "read_type n tab ts"; auto split: prod.splits list.splits)

private lemma reference_run_reader:
  assumes valid: "type_path_tree_valid tab child" and lifetime: "reference_lifetime_valid tab l"
    and plain: "l = None \<and> m = Shared \<longrightarrow> unprefixed_type_tree child"
    and read: "read_type n tab (complete_type_prefix_tokens (type_path_tree_prefix child) @ rest) = Some (t,rest)"
  shows "read_type (Suc k + n) tab (complete_type_prefix_tokens (reference_run_prefix k l m (type_path_tree_prefix child)) @ rest)
    = Some (reference_run_type k l m t,rest)"
proof -
  let ?ts = "complete_type_prefix_tokens (type_path_tree_prefix child) @ rest"
  let ?base = "reference_lifetime_tokens l @ reference_mut_tokens m @ ?ts"
  have starts: "?base = [] \<or> (\<exists>x xs. ?base = x # xs \<and> x \<noteq> ty_sym ''&'' \<and> x \<noteq> ty_sym ''&&'')"
  proof (cases "l = None \<and> m = Shared")
    case True
    have unprefixed: "unprefixed_type_tree child" using plain True by simp
    obtain first more where head: "complete_type_prefix_tokens (type_path_tree_prefix child) = first # more"
      and ok: "first \<noteq> ty_sym ''&''" "first \<noteq> ty_sym ''&&''"
      by (rule type_path_tree_token_front[OF valid unprefixed]; rule that; auto simp: token_name_def ty_sym_def)
    then show ?thesis using True by (simp add: reference_lifetime_tokens_def)
  next
    case False
    have "l \<noteq> None \<or> m = Mut" using False by (cases m; auto)
    then show ?thesis using explicit_reference_start[of l m ?ts] by blast
  qed
  have chain: "read_type (Suc k + n) tab (reference_ampersands (Suc k) @ ?base) = Some (reference_run_type k l m t,rest)"
  proof (induction k)
    case 0
    have lt: "read_lifetime tab (Atom NameTok (CHR 0x27 # s)) = Some a" if "l = Some (s,a)" for s a
      by (rule reference_lifetime_parsed[OF lifetime that])
    have head: "reference_type_tokens l m ?ts = reference_ampersands (Suc 0) @ ?base"
      using prepend_reference_run[OF starts, of 0] by (simp only: reference_type_tokens_def reference_ampersands.simps(1) append_Nil)
    show ?case using canonical_reference_reader[where l=l and m=m, OF type_path_tree_reference_target[OF valid] lt read]
      by (simp only: head reference_run_type.simps add_Suc add_0)
  next
    case (Suc k)
    have target: "starts_reference_target tab (reference_ampersands (Suc k) @ ?base)"
      by (cases k; simp add: ty_sym_def)
    have head: "reference_type_tokens None Shared (reference_ampersands (Suc k) @ ?base) =
        reference_ampersands (Suc (Suc k)) @ ?base"
      unfolding reference_type_tokens_def reference_lifetime_tokens_def[where l=None]
      by (simp only: option.case reference_mut_tokens.simps append_Nil prepend_reference_run[OF starts])
    have lt: "read_lifetime tab (Atom NameTok (CHR 0x27 # s)) = Some a" if "None = Some (s,a)" for s a
      using that by simp
    show ?case using canonical_reference_reader[where l=None and m=Shared, OF target lt Suc.IH]
      by (simp only: head reference_run_type.simps add_Suc option.map)
  qed
  show ?thesis unfolding reference_prefix_tokens append_assoc by (rule chain)
qed

private lemma read_callable_layout:
  assumes args: "ty_map_options (whole (read_type n tab)) (ty_csv body) = Some params"
    and ret: "read_type n tab after = Some (result,rest)"
  shows "read_type (Suc n) tab (token_name ''dyn'' # token_name ''Fn'' # Group Round body # ty_sym ''->'' # after) =
        Some (TyDynFn params result,rest)"
  by (subst read_type.simps(2); simp add: token_name_def ty_sym_def args ret del: read_type.simps)

lemma read_normalized_type_path_tree:
  assumes "type_path_tree_valid tab f" "type_path_tree_depth f \<le> fuel"
  shows "whole (read_type fuel tab) (normalized_tree_tokens f) = Some (type_path_tree_ast tab f)"
  using assms
proof (induction f arbitrary: fuel)
  case (SquareTypeTree len child)
  obtain n where fuel: "fuel = Suc n" using SquareTypeTree.prems(2) by (cases fuel; auto)
  let ?body = "normalized_tree_tokens child"
  let ?semi = "ty_sym '';''"
  have parsed: "whole (read_type n tab) ?body = Some (type_path_tree_ast tab child)"
    using SquareTypeTree.prems by (intro SquareTypeTree.IH; simp add: fuel)
  have flat: "opaque_angle_chunk ?semi 0 ?body"
    by (intro zero_angle_span_opaque generic_path_typed_separator; simp_all)
  show ?case
  proof (cases len)
    case None
    have split: "ty_parts ?semi ?body = [?body]"
      using split_angle_joined_parts[of ?semi "[?body]"] flat by (simp add: ty_sym_def)
    have shape: "normalized_tree_tokens (SquareTypeTree None child) = [Group Square ?body]"
      unfolding normalized_tree_tokens_def type_path_tree_prefix.simps square_type_prefix.simps
        complete_type_prefix_tokens_def printed_type_prefix.select_convs closing_angle_tokens.simps append_Nil2
      by (simp only: expand_type_group_token expand_type_tokens_simps(1))
    show ?thesis using read_slice_type[OF split parsed, where rest="[]"]
      unfolding fuel None shape by (simp only: whole_def type_path_tree_ast.simps square_type_ast.simps option.case prod.case list.case)
  next
    case (Some size)
    let ?count = "Atom LiteralTok (decimal_text size)"
    have atom: "angle_span ?semi 0 [?count] = Some 0" by (simp add: ty_sym_def)
    have split: "ty_parts ?semi (?body @ [?semi,?count]) = [?body,[?count]]"
      using split_angle_joined_parts[of ?semi "[?body,[?count]]"] flat zero_angle_span_opaque[OF atom] by (simp add: ty_sym_def)
    have shape: "normalized_tree_tokens (SquareTypeTree (Some size) child) = [Group Square (?body @ [?semi,?count])]"
      unfolding normalized_tree_tokens_def type_path_tree_prefix.simps square_type_prefix.simps
        complete_type_prefix_tokens_def printed_type_prefix.select_convs closing_angle_tokens.simps append_Nil2
      by (simp only: expand_type_group_token expand_type_tokens_simps(1,3); simp add: ty_sym_def)
    show ?thesis using read_array_type[OF split parsed decode_decimal, where rest="[]"]
      unfolding fuel Some shape by (simp only: whole_def type_path_tree_ast.simps square_type_ast.simps option.case prod.case list.case)
  qed
next
  case (CallableTypeTree fs ret)
  obtain n where fuel: "fuel = Suc n" using CallableTypeTree.prems(2) by (cases fuel; auto)
  have args: "list_all (type_path_tree_valid tab) fs" and ret: "type_path_tree_valid tab ret"
    using CallableTypeTree.prems(1) by simp_all
  let ?chunks = "map normalized_tree_tokens fs"
  let ?body = "join_tokens (ty_sym '','') ?chunks"
  have valid: "list_all (\<lambda>c. c \<noteq> [] \<and> opaque_angle_chunk (ty_sym '','') 0 c) ?chunks"
    using args normalized_tree_parts by (auto simp: list_all_iff)
  have depth: "fold max (map type_path_tree_depth fs) 0 \<le> n"
    using CallableTypeTree.prems(2) unfolding fuel by simp
  have children: "whole (read_type n tab) (normalized_tree_tokens g) = Some (type_path_tree_ast tab g)"
    if "g \<in> set fs" for g
  proof -
    have member: "type_path_tree_depth g \<in> set (map type_path_tree_depth fs)" using that by simp
    have child: "type_path_tree_depth g \<le> n" using fold_max_ge[OF member, of 0] depth by arith
    show ?thesis using args that child by (intro CallableTypeTree.IH(1); auto simp: list_all_iff)
  qed
  have pieces: "ty_map_options (whole (read_type n tab)) ?chunks = Some (map (type_path_tree_ast tab) fs)"
    using children by (induction fs; simp)
  have parsed: "ty_map_options (whole (read_type n tab)) (ty_csv ?body) = Some (map (type_path_tree_ast tab) fs)"
    unfolding csv_of_angle_chunks[OF valid] by (rule pieces)
  have enough: "type_path_tree_depth ret \<le> n" using CallableTypeTree.prems(2) unfolding fuel by simp
  have result: "read_type n tab (normalized_tree_tokens ret) = Some (type_path_tree_ast tab ret,[])"
    using CallableTypeTree.IH(2)[OF ret enough] unfolding whole_def
    by (cases "read_type n tab (normalized_tree_tokens ret)"; auto split: prod.splits list.splits)
  show ?case using read_callable_layout[OF parsed result] unfolding fuel normalized_callable_tokens
    by (simp only: whole_def type_path_tree_ast.simps option.case prod.case list.case)
next
  case (ReferenceTypeTree count l m child)
  obtain n where fuel: "fuel = Suc count + n" using ReferenceTypeTree.prems(2)
    by (intro that[of "fuel - Suc count"]; simp; arith)
  have valid: "type_path_tree_valid tab child" and lifetime: "reference_lifetime_valid tab l"
    and plain: "l = None \<and> m = Shared \<longrightarrow> unprefixed_type_tree child"
    using ReferenceTypeTree.prems(1) by simp_all
  have depth: "type_path_tree_depth child \<le> n" using ReferenceTypeTree.prems(2) unfolding fuel by simp
  let ?tokens = "complete_type_prefix_tokens (type_path_tree_prefix child)"
  have read: "read_type n tab (?tokens @ []) = Some (type_path_tree_ast tab child,[])"
    using ReferenceTypeTree.IH[OF valid depth, unfolded normalized_tree_tokens_def whole_type_after_expanding] unfolding whole_def
    by (cases "read_type n tab ?tokens"; auto split: prod.splits list.splits)
  show ?case using reference_run_reader[OF valid lifetime plain read, where k=count]
    unfolding fuel type_path_tree_ast.simps normalized_tree_tokens_def whole_type_after_expanding type_path_tree_prefix.simps
    by (simp only: append_Nil2 whole_def option.case prod.case list.case)
next
  case (TupleTypeTree fs)
  obtain n where fuel: "fuel = Suc n" using TupleTypeTree.prems(2) by (cases fuel; auto)
  have args: "list_all (type_path_tree_valid tab) fs" and ne: "fs \<noteq> []"
    using TupleTypeTree.prems(1) by simp_all
  let ?chunks = "map normalized_tree_tokens fs"
  let ?body = "join_tokens (ty_sym '','') (type_tuple_chunks ?chunks)"
  have valid: "list_all (\<lambda>c. c \<noteq> [] \<and> opaque_angle_chunk (ty_sym '','') 0 c) ?chunks"
    using args normalized_tree_parts by (auto simp: list_all_iff)
  have nz: "?chunks \<noteq> []" using ne by simp
  have depth: "fold max (map type_path_tree_depth fs) 0 \<le> n"
    using TupleTypeTree.prems(2) unfolding fuel by simp
  have children: "whole (read_type n tab) (normalized_tree_tokens g) = Some (type_path_tree_ast tab g)"
    if "g \<in> set fs" for g
  proof -
    have member: "type_path_tree_depth g \<in> set (map type_path_tree_depth fs)" using that by simp
    have child: "type_path_tree_depth g \<le> n" using fold_max_ge[OF member, of 0] depth by arith
    show ?thesis using args that child by (intro TupleTypeTree.IH; auto simp: list_all_iff)
  qed
  have pieces: "ty_map_options (whole (read_type n tab)) ?chunks = Some (map (type_path_tree_ast tab) fs)"
    using children by (induction fs; simp)
  have parsed: "ty_map_options (whole (read_type n tab)) (ty_csv ?body) = Some (map (type_path_tree_ast tab) fs)"
    unfolding read_type_tuple_arguments(1)[OF valid nz] by (rule pieces)
  have singleton: "ty_parts (ty_sym '','') ?body \<noteq> [?body]" if "map (type_path_tree_ast tab) fs = [t]" for t
    using arg_cong[OF that, where f=length] by (intro read_type_tuple_arguments(2)[OF valid nz]; simp)
  have nonempty: "map (type_path_tree_ast tab) fs \<noteq> []" using ne by simp
  show ?case using read_tuple_type[OF parsed nonempty singleton, where rest="[]"]
    unfolding normalized_tuple_tokens fuel tuple_chunks_have_trailing_comma
    by (simp only: whole_def type_path_tree_ast.simps option.case prod.case list.case)
next
  case NeverTypeTree
  then show ?case by (cases fuel; simp add: normalized_tree_tokens_def complete_type_prefix_tokens_def whole_def ty_sym_def)
next
  case UnitTypeTree
  then show ?case by (cases fuel; simp add: normalized_tree_tokens_def complete_type_prefix_tokens_def
      whole_def ty_csv_def ty_parts_def ty_sym_def Let_def)
next
  case InferredTypeTree
  then show ?case by (cases fuel; simp add: normalized_tree_tokens_def complete_type_prefix_tokens_def
      whole_def ty_csv_def ty_parts_def ty_sym_def Let_def)
next
  case (TypePathTree p ts)
  obtain n where fuel: "fuel = Suc n" using TypePathTree.prems(2) by (cases fuel; auto)
  have valid: "plain_path_valid tab p" and args: "list_all (type_path_tree_valid tab) ts"
    using TypePathTree.prems by simp_all
  show ?case
  proof (cases "ts = []")
    case True
    show ?thesis using read_named_type_with_empty_suffix[OF valid, of n]
      unfolding fuel True normalized_tree_tokens_simps by (simp only: whole_def type_path_tree_ast.simps list.map option.case prod.case list.case)
  next
    case False
    let ?chunks = "map normalized_tree_tokens ts"
    have chunks: "list_all balanced_angles ?chunks"
      "list_all (\<lambda>c. c \<noteq> [] \<and> opaque_angle_chunk (ty_sym '','') 0 c) ?chunks"
      using args normalized_tree_parts by (auto simp: list_all_iff)
    have depth: "fold max (map type_path_tree_depth ts) 0 \<le> n"
      using TypePathTree.prems(2) unfolding fuel by simp
    have children: "whole (read_type n tab) (normalized_tree_tokens g) = Some (type_path_tree_ast tab g)"
      if "g \<in> set ts" for g
    proof -
      have member: "type_path_tree_depth g \<in> set (map type_path_tree_depth ts)" using that by simp
      have child: "type_path_tree_depth g \<le> n" using fold_max_ge[OF member, of 0] depth by arith
      show ?thesis using args that child by (intro TypePathTree.IH; auto simp: list_all_iff)
    qed
    have pieces: "ty_map_options (whole (read_type n tab)) ?chunks = Some (map (type_path_tree_ast tab) ts)"
      using children by (induction ts; simp)
    show ?thesis using read_type_with_argument_parts[OF valid chunks pieces, of "[]"]
      unfolding fuel normalized_tree_tokens_simps(2)[OF False]
      by (simp only: whole_def append_Nil2 type_path_tree_ast.simps option.case prod.case list.case)
  qed
qed

lemma read_complete_type_path_tree:
  assumes "type_path_tree_valid tab f" "type_path_tree_depth f \<le> fuel"
  shows "whole (read_type fuel tab) (complete_type_prefix_tokens (type_path_tree_prefix f)) =
    Some (type_path_tree_ast tab f)"
proof -
  let ?ts = "complete_type_prefix_tokens (type_path_tree_prefix f)"
  have read: "read_type fuel tab (expand_type_tokens ?ts) = Some (type_path_tree_ast tab f,[])"
    using read_normalized_type_path_tree[OF assms] unfolding normalized_tree_tokens_def whole_def
    by (cases "read_type fuel tab (expand_type_tokens ?ts)"; auto split: prod.splits list.splits)
  show ?thesis using read unfolding read_type_expands_angles whole_def
    by (cases "read_type fuel tab ?ts"; auto split: prod.splits)
qed

lemma closed_angle_list_append:
  assumes "ty_take_angles n acc tokens = Some (inside,[])"
  shows "ty_take_angles n acc (tokens @ rest) = Some (inside,rest)"
  using assms
proof (induction tokens arbitrary: n acc)
  case Nil
  then show ?case by simp
next
  case (Cons t ts)
  obtain a b where angle: "ty_angle_delta t = (a,b)" by (cases "ty_angle_delta t")
  show ?case
  proof (cases "b > n")
    case False
    have more: "ty_take_angles (n + a - b) (t # acc) ts = Some (inside,[])"
      using Cons.prems False by (simp add: angle Let_def)
    show ?thesis using Cons.IH[OF more] False by (simp add: angle Let_def)
  next
    case True
    have suffix: "replicate (b-n-1) (ty_sym ''>'') @ ts = []"
      and head: "rev acc @ replicate n (ty_sym ''>'') = inside"
      using Cons.prems True by (simp_all add: angle Let_def)
    have empty: "ts = []" "replicate (b-n-1) (ty_sym ''>'') = []" using suffix by simp_all
    have no_split: "b - Suc n = 0" using empty(2) by simp
    show ?thesis using head unfolding empty(1)
      by (simp add: angle True no_split Let_def del: replicate_empty)
  qed
qed

lemma closed_opening_angle_list_append:
  assumes "ty_open_angles tokens = Some (inside,[])"
  shows "ty_open_angles (tokens @ rest) = Some (inside,rest)"
  using assms
proof (cases tokens)
  case Nil
  then show ?thesis using assms by simp
next
  case (Cons t ts)
  show ?thesis
  proof (cases t)
    case (Atom kind word)
    show ?thesis using assms unfolding Cons Atom
      by (cases kind; auto split: if_splits intro: closed_angle_list_append)
  qed (use assms in \<open>simp add: Cons\<close>)
qed

private lemma nonempty_angle_path_suffix:
  "path_end (ty_sym ''<'' # xs)"
proof (cases xs)
  case Nil
  then show ?thesis by (simp add: ty_sym_def)
next
  case (Cons t ts)
  show ?thesis
  proof (cases t)
    case (Atom kind word)
    then show ?thesis unfolding Cons Atom by (cases kind; simp add: ty_sym_def)
  qed (simp add: Cons ty_sym_def)
qed

lemma read_path_before_angle:
  assumes path: "plain_path_valid tab p"
  shows "read_path tab (plain_type_tokens p @ ty_sym ''<'' # ts) =
    Some (plain_type_ids p,ty_sym ''<'' # ts)"
proof (cases p)
  case (PlainRelative ns)
  have names: "written_path_names tab ns" "ns \<noteq> []" using path unfolding PlainRelative by simp_all
  show ?thesis unfolding PlainRelative plain_type_tokens.simps plain_type_ids.simps
    by (rule read_relative_written_path[OF names nonempty_angle_path_suffix])
next
  case (PlainAbsolute root ns)
  have names: "written_path_names tab ns" "ns \<noteq> []" "symbol tab [] = Some root"
    using path unfolding PlainAbsolute by simp_all
  show ?thesis unfolding PlainAbsolute plain_type_tokens.simps plain_type_ids.simps append_Cons
    by (rule read_absolute_written_path[OF names(1,2) nonempty_angle_path_suffix names(3)])
qed

private lemma read_type_after_known_named_path:
  assumes path: "plain_path_valid tab p"
    and actual: "read_path tab (plain_type_tokens p @ after) = Some (plain_type_ids p,after)"
  shows "read_type (Suc n) tab (plain_type_tokens p @ after) =
    (case ty_open_angles after of None \<Rightarrow> Some (path_type tab (plain_type_ids p) [],after)
    | Some (as,more) \<Rightarrow> map_option (\<lambda>ts. (path_type tab (plain_type_ids p) ts,more))
           (ty_map_options (whole (read_type n tab)) (ty_csv as)))"
proof (cases p)
  case (PlainRelative ns)
  obtain s i ss where ns: "ns = (s,i) # ss" using path unfolding PlainRelative by (cases ns; auto)
  have starts: "plain_type_tokens p @ after = Atom NameTok s # ((case ss of [] \<Rightarrow> [] | _ \<Rightarrow> ty_sym ''::'' # written_path_tokens ss) @ after)"
    unfolding PlainRelative ns by (cases ss; simp_all)
  have ident: "ty_ident s" using path unfolding PlainRelative ns by (simp add: written_path_names_def)
  then have good: "s \<noteq> ''_''" "s \<noteq> ''dyn''" by (simp_all add: ty_ident_def)
  show ?thesis using actual unfolding starts
    by (subst read_type.simps(2); simp add: good del: read_type.simps)
next
  case (PlainAbsolute root ns)
  show ?thesis using actual unfolding PlainAbsolute plain_type_tokens.simps plain_type_ids.simps append_Cons
    by (subst read_type.simps(2); simp add: ty_sym_def del: read_type.simps)
qed

lemma read_type_path_tree_at_boundary:
  assumes form: "type_path_tree_valid tab f" and fuel: "type_path_tree_depth f \<le> k"
    and stop: "path_end rest" "ty_open_angles rest = None"
  shows "read_type k tab (complete_type_prefix_tokens (type_path_tree_prefix f) @ rest) =
     Some (type_path_tree_ast tab f,rest)"
  using form fuel
proof (induction f arbitrary: k rule: measure_induct_rule[where f=size])
  case (less f)
  note form = less.prems(1) and fuel = less.prems(2)
  show ?case
  proof (cases f)
    case (SquareTypeTree len child)
    obtain n where count: "k = Suc n" using fuel unfolding SquareTypeTree by (cases k; auto)
    have cons: "whole (read_type (Suc n) tab) [Group Square body] = Some t \<Longrightarrow>
       read_type (Suc n) tab (Group Square body # rest) = Some (t,rest)" for body t
      by (auto simp: whole_def[of _ "[Group Square body]"] map_option_eq_Some Option.bind_eq_Some_conv
         split: option.splits list.splits prod.splits lexeme.splits lex_kind.splits if_splits)
    obtain body where group: "complete_type_prefix_tokens (type_path_tree_prefix f) = [Group Square body]"
      by (cases len; simp add: SquareTypeTree complete_type_prefix_tokens_def square_type_prefix.simps)
    show ?thesis unfolding group count append.simps
      by (rule cons[OF read_complete_type_path_tree[OF form fuel, unfolded group count]])
  next
    case (CallableTypeTree fs ret)
    obtain n where count: "k = Suc n" using fuel unfolding CallableTypeTree by (cases k; auto)
    let ?body = "join_tokens (ty_sym '','') (map complete_type_prefix_tokens (map type_path_tree_prefix fs))"
    let ?ret = "complete_type_prefix_tokens (type_path_tree_prefix ret)"
    let ?params = "map (type_path_tree_ast tab) fs"
    have valid: "type_path_tree_valid tab ret" and enough: "type_path_tree_depth ret \<le> n"
      using form fuel unfolding CallableTypeTree count by simp_all
    have alone: "read_type n tab ?ret = Some (type_path_tree_ast tab ret,[])"
      using read_complete_type_path_tree[OF valid enough] unfolding whole_def
      by (cases "read_type n tab ?ret"; auto split: prod.splits list.splits)
    have args: "ty_map_options (whole (read_type n tab)) (ty_csv ?body) = Some ?params"
    proof -
      have known: "read_type (Suc n) tab (token_name ''dyn'' # token_name ''Fn'' # Group Round ?body #
            ty_sym ''->'' # ?ret) = Some (TyDynFn ?params (type_path_tree_ast tab ret),[])"
        using read_complete_type_path_tree[OF form fuel] unfolding whole_def
          CallableTypeTree count type_path_tree_ast.simps type_path_tree_prefix.simps complete_callable_tokens
        by (auto split: prod.splits list.splits option.splits simp del: read_type.simps)
      show ?thesis using known
        by (subst (asm) read_type.simps(2); simp add: token_name_def ty_sym_def alone
            Option.bind_eq_Some_conv del: read_type.simps map_map)
    qed
    have result: "read_type n tab (?ret @ rest) = Some (type_path_tree_ast tab ret,rest)"
      by (rule less.IH[OF _ valid enough]; simp add: CallableTypeTree)
    show ?thesis unfolding CallableTypeTree count type_path_tree_ast.simps type_path_tree_prefix.simps complete_callable_tokens append_Cons
      by (rule read_callable_layout[OF args result])
  next
    case (ReferenceTypeTree count l m child)
    obtain n where steps: "k = Suc count + n" using fuel unfolding ReferenceTypeTree
      by (intro that[of "k - Suc count"]; simp; arith)
    have valid: "type_path_tree_valid tab child" and lifetime: "reference_lifetime_valid tab l"
      and plain: "l = None \<and> m = Shared \<longrightarrow> unprefixed_type_tree child"
      using form unfolding ReferenceTypeTree by simp_all
    have enough: "type_path_tree_depth child \<le> n" using fuel unfolding steps ReferenceTypeTree by simp
    have parsed: "read_type n tab (complete_type_prefix_tokens (type_path_tree_prefix child) @ rest) =
         Some (type_path_tree_ast tab child,rest)"
      by (rule less.IH[OF _ valid enough]; simp add: ReferenceTypeTree)
    show ?thesis unfolding steps ReferenceTypeTree type_path_tree_prefix.simps type_path_tree_ast.simps
      by (rule reference_run_reader[OF valid lifetime plain parsed])
  next
    case (TupleTypeTree fs)
    obtain n where count: "k = Suc n" using fuel unfolding TupleTypeTree by (cases k; auto)
    have cons: "whole (read_type (Suc n) tab) [Group Round body] = Some t \<Longrightarrow>
       read_type (Suc n) tab (Group Round body # rest) = Some (t,rest)" for body t
      by (simp add: whole_def map_option_eq_Some split: option.splits)
    obtain body where group: "complete_type_prefix_tokens (type_path_tree_prefix f) = [Group Round body]"
      by (simp add: TupleTypeTree complete_type_prefix_tokens_def tuple_type_prefix_def)
    show ?thesis unfolding group count append.simps
      by (rule cons[OF read_complete_type_path_tree[OF form fuel, unfolded group count]])
  next
    case NeverTypeTree
    then show ?thesis using fuel by (cases k; simp add: complete_type_prefix_tokens_def ty_sym_def)
  next
    case UnitTypeTree
    then show ?thesis using fuel by (cases k; simp add: complete_type_prefix_tokens_def ty_csv_def ty_parts_def ty_sym_def Let_def)
  next
    case InferredTypeTree
    then show ?thesis using fuel by (cases k; simp add: complete_type_prefix_tokens_def ty_csv_def ty_parts_def ty_sym_def Let_def)
  next
    case (TypePathTree p ts)
    note shape = TypePathTree
    have path: "plain_path_valid tab p" using form unfolding shape by simp
    obtain n where n: "k = Suc n" using fuel unfolding shape by (cases k; auto)
    let ?prefix = "type_path_tree_prefix f"
    let ?tokens = "complete_type_prefix_tokens ?prefix"
    show ?thesis
    proof (cases "ts = []")
      case True
      have tokens: "?tokens = plain_type_tokens p"
        unfolding shape True by (simp add: type_path_prefix_def complete_type_prefix_tokens_def)
      have lookup: "read_path tab (?tokens @ rest) = Some (plain_type_ids p,rest)"
      proof (cases p)
        case (PlainRelative ns)
        have names: "written_path_names tab ns" "ns \<noteq> []" using path unfolding PlainRelative by simp_all
        show ?thesis unfolding tokens PlainRelative plain_type_tokens.simps plain_type_ids.simps
          by (rule read_relative_written_path[OF names stop(1)])
      next
        case (PlainAbsolute rt ns)
        have names: "written_path_names tab ns" "ns \<noteq> []" "symbol tab [] = Some rt"
          using path unfolding PlainAbsolute by simp_all
        show ?thesis unfolding tokens PlainAbsolute plain_type_tokens.simps plain_type_ids.simps append_Cons
          by (rule read_absolute_written_path[OF names(1,2) stop(1) names(3)])
      qed
      show ?thesis using read_type_after_known_named_path[OF path lookup[unfolded tokens], of n]
        by (simp only: n tokens shape True type_path_tree_ast.simps list.map stop(2) option.case
          type_path_tree_prefix.simps refl if_True complete_type_prefix_tokens_def
          type_path_prefix_def printed_type_prefix.select_convs closing_angle_tokens.simps append_Nil2)
    next
      case False
      let ?args = "join_type_prefixes (map type_path_tree_prefix ts)"
      let ?head = "ty_sym ''<'' # type_prefix_tokens ?args @ closing_angle_tokens (Suc (type_closing_count ?args))"
      have tokens: "?tokens = plain_type_tokens p @ ?head"
        unfolding complete_type_prefix_tokens_def shape
        by (simp add: False generic_type_path_prefix_def Let_def append_assoc del: closing_angle_tokens.simps)
      let ?chunks = "map (\<lambda>f. expand_type_tokens (complete_type_prefix_tokens (type_path_tree_prefix f))) ts"
      let ?balanced = "join_tokens (ty_sym '','') ?chunks"
      have normalized: "expand_type_tokens ?head = ty_sym ''<'' # ?balanced @ [ty_sym ''>'']"
      proof -
        have left: "expand_type_tokens (plain_type_tokens p) = plain_type_tokens p"
        proof -
          have "expand_type_tokens (written_path_tokens ns) = written_path_tokens ns" for ns
            by (induction ns; simp add: ty_sym_def)
          then show ?thesis by (cases p; simp add: ty_sym_def)
        qed
        have eq: "expand_type_tokens ?tokens = normalized_generic_tokens p ?chunks"
          unfolding shape by (simp only: type_path_tree_prefix.simps False if_False expand_generic_type_path_prefix map_map comp_def)
        show ?thesis using eq unfolding tokens normalized_generic_tokens_def
          by (simp only: expand_type_tokens_simps(3) left same_append_eq)
      qed
      have body: "balanced_angles ?balanced"
      proof -
        have chunks: "list_all balanced_angles ?chunks"
          using form[unfolded shape] normalized_tree_parts
          by (auto simp: normalized_tree_tokens_def list_all_iff)
        show ?thesis by (rule generic_type_many_balanced[OF chunks])
      qed
      have angle_read: "ty_open_angles (expand_type_tokens ?head) = Some (?balanced,[])"
        using open_balanced_angles[OF body, of "[]"] by (simp only: normalized append_Cons append_Nil)
      obtain inside where raw: "ty_open_angles ?head = Some (inside,[])"
        using angle_read unfolding angle_open_expands_types
        by (cases "ty_open_angles ?head"; auto split: prod.splits)
      have more: "ty_open_angles (?head @ rest) = Some (inside,rest)"
        by (rule closed_opening_angle_list_append[OF raw])
      have own: "read_path tab ?tokens = Some (plain_type_ids p,?head)"
        unfolding tokens by (rule read_path_before_angle[OF path])
      have after: "read_path tab (?tokens @ rest) = Some (plain_type_ids p,?head @ rest)"
        unfolding tokens append_assoc append_Cons by (rule read_path_before_angle[OF path])
      let ?types = "ty_map_options (whole (read_type n tab)) (ty_csv inside)"
      have known: "whole (read_type k tab) ?tokens = Some (type_path_tree_ast tab f)"
        by (rule read_complete_type_path_tree[OF form fuel])
      have trace: "read_type (Suc n) tab ?tokens =
         map_option (\<lambda>ts. (path_type tab (plain_type_ids p) ts,[])) ?types"
        using read_type_after_known_named_path[OF path own[unfolded tokens], of n]
        by (simp only: tokens[symmetric] raw option.case prod.case)
      have parsed: "map_option (\<lambda>ts. path_type tab (plain_type_ids p) ts) ?types =
            Some (type_path_tree_ast tab f)"
      proof -
        note outer_only = known[unfolded n, simplified whole_def[of "read_type (Suc n) tab" ?tokens] trace]
        show ?thesis using outer_only
          by (cases ?types; simp only: option.map option.case prod.case list.case)
      qed
      have replay: "read_type (Suc n) tab (?tokens @ rest) =
         map_option (\<lambda>ts. (path_type tab (plain_type_ids p) ts,rest)) ?types"
        using read_type_after_known_named_path[OF path after[unfolded tokens append_assoc], of n]
        by (simp only: more option.case prod.case tokens append_assoc)
      show ?thesis unfolding n replay using parsed by (cases ?types; simp)
    qed
  qed
qed

private lemma source_plain_path_layout:
  assumes "plain_path_valid tab p"
  shows "type_text tab (path_type tab (plain_type_ids p) []) = plain_type_text p"
proof -
  have spelling: "integer_type_text i = s" if "map_of int_types s = Some i" for i s
  proof -
    have "(s,i) \<in> set int_types" by (rule map_of_SomeD[OF that])
    then show ?thesis by (cases i; simp add: int_types_def integer_type_text_def)
  qed
  have name_layout: "path_names tab (map snd names) = map fst names" if "written_path_names tab names" for names
    using that
  proof (induction names)
    case Nil
    then show ?case by (simp add: path_names_def)
  next
    case (Cons x xs)
    obtain s i where x: "x = (s,i)" by (cases x)
    have sym: "symbol tab s = Some i" and more: "written_path_names tab xs"
      using Cons.prems unfolding x written_path_names_def by simp_all
    show ?case using Cons.IH[OF more] printed_name[OF sym]
      by (simp add: x path_names_def name_text_def)
  qed
  have relatives: "type_text tab (path_type tab (map snd names) []) = text_join ''::'' (map fst names)"
    if "written_path_names tab names" for names
  proof (cases names)
    case Nil
    then show ?thesis by (simp add: path_type_def qualified_type_def path_names_def path_text_def angles_def)
  next
    case (Cons q more)
    obtain s i where q: "q = (s,i)" by (cases q)
    have names: "path_names tab (map snd names) = map fst names" by (rule name_layout[OF that])
    have print: "path_text tab (map snd names) = text_join ''::'' (map fst names)"
      by (rule print_relative_written_path[OF that])
    show ?thesis unfolding path_type_def Let_def names
      using print unfolding Cons q
      by (cases more; auto simp: named_type_def qualified_type_def angles_def spelling split: option.splits)
  qed
  show ?thesis
  proof (cases p)
    case (PlainRelative ns)
    have valid: "written_path_names tab ns" using assms unfolding PlainRelative by simp
    show ?thesis using relatives[OF valid] unfolding PlainRelative by simp
  next
    case (PlainAbsolute rt ns)
    have valid: "written_path_names tab ns" "ns \<noteq> []" "symbol tab [] = Some rt"
      using assms unfolding PlainAbsolute by simp_all
    have names: "path_names tab (rt # map snd ns) = [] # map fst ns"
      using printed_name[OF valid(3)] name_layout[OF valid(1)]
      unfolding path_names_def name_text_def by simp
    have print: "path_text tab (rt # map snd ns) = ''::'' @ text_join ''::'' (map fst ns)"
      by (rule print_absolute_written_path[OF valid])
    have qualified_shape: "path_type tab (rt # map snd ns) [] = TyAdt (source_path (rt # map snd ns)) []"
      using valid(2) unfolding path_type_def Let_def names
      by (cases ns; simp add: qualified_type_def)
    show ?thesis unfolding PlainAbsolute plain_type_ids.simps plain_type_text.simps qualified_shape
      by (simp add: print angles_def)
  qed
qed

private lemma source_path_type_decomposition:
  assumes path: "qualified_path_type_reader n tab tokens = Some (v,rest)"
    and source: "list_all (source_token_valid tab) tokens"
  obtains p args chunks where "plain_path_valid tab p" "v = path_type tab (plain_type_ids p) args"
    "ty_map_options (whole (read_type n tab)) chunks = Some args"
    "list_all (list_all (source_token_valid tab)) chunks" "list_all (source_token_valid tab) rest"
proof -
  obtain ids after where parsed: "read_path tab tokens = Some (ids,after)"
    using path by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
  obtain p where p: "plain_path_valid tab p" "plain_type_ids p = ids" "tokens = plain_type_tokens p @ after"
    using read_path_image[OF parsed source] by blast
  have after: "list_all (source_token_valid tab) after" using source unfolding p(3) by (simp add: list_all_append)
  show thesis
  proof (cases "ty_open_angles after")
    case None
    have shape: "v = path_type tab (plain_type_ids p) []" "rest = after"
      using path unfolding parsed Option.bind.simps prod.case None p(2) by simp_all
    show thesis by (rule that[OF p(1) shape(1), of "[]"]; simp add: after shape(2))
  next
    case (Some pair)
    obtain inside suffix where pair: "pair = (inside,suffix)" by (cases pair)
    obtain args where args: "ty_map_options (whole (read_type n tab)) (ty_csv inside) = Some args"
      and shape: "v = path_type tab (plain_type_ids p) args" "rest = suffix"
      using path unfolding parsed Option.bind.simps prod.case Some pair p(2)
      by (auto simp: map_option_eq_Some)
    have groups: "list_all (source_token_valid tab) inside" "list_all (source_token_valid tab) rest"
      using ty_angle_result_has_source_tokens[OF after Some[unfolded pair]] unfolding shape(2) by blast+
    show thesis by (rule that[OF p(1) shape(1) args ty_csv_keeps_tokens[OF groups(1)] groups(2)])
  qed
qed

lemma source_type_semicolon_parts:
  assumes source: "list_all (source_token_valid tab) body"
  shows "list_all (list_all (source_token_valid tab)) (ty_parts (ty_sym '';'') body)"
  unfolding ty_parts_def by (rule ty_split_keeps_tokens[OF source]; simp)

lemma square_type_result:
  assumes "read_type (Suc k) tab (Group Square args # tail) = Some (t,rest)"
  obtains body child where "ty_parts (ty_sym '';'') args = [body]"
        "whole (read_type k tab) body = Some child" "t = TySlice child" "rest = tail"
     | body child n where "\<exists>word. ty_parts (ty_sym '';'') args = [body,[Atom LiteralTok word]]"
        "whole (read_type k tab) body = Some child" "t = TyArray child n" "rest = tail"
proof -
  let ?parts = "ty_parts (ty_sym '';'') args"
  obtain body others where body: "?parts = body # others"
    using assms by (cases ?parts; subst (asm) read_type.simps(2); simp)
  show ?thesis
  proof (cases others)
    case Nil
    then show ?thesis using assms body
      apply (subst (asm) read_type.simps(2))
      by (simp only: list.case lexeme.case delim.case; auto simp: map_option_eq_Some intro: that(1))
  next
    case (Cons a more)
    obtain word where a: "a = [Atom LiteralTok word]" "more = []"
      using assms unfolding body Cons
      apply (subst (asm) read_type.simps(2))
      using body[unfolded Cons]
      by (cases a; auto split: lexeme.splits lex_kind.splits list.splits simp del: read_type.simps)
    obtain child v where ast: "whole (read_type k tab) body = Some child" "t = TyArray child (nat v)" "rest = tail"
      using assms a unfolding body Cons
      apply (subst (asm) read_type.simps(2))
      using body[unfolded Cons]
      by (auto simp: Option.bind_eq_Some_conv split: prod.splits if_splits del: read_type.simps)
    have parts: "\<exists>word. ?parts = [body,[Atom LiteralTok word]]" using a body Cons by blast
    show ?thesis by (rule that(2)[OF parts ast])
  qed
qed

lemma read_source_callable_type:
  assumes "read_type (Suc n) tab (token_name ''dyn'' # tokens) = Some (TyDynFn args ret,rest)"
  obtains inner following where
    "tokens = token_name ''Fn'' # Group Round inner # following"
    "ty_map_options (whole (read_type n tab)) (ty_csv inner) = Some args"
    "(if ty_starts (ty_sym ''->'') following then read_type n tab (tl following) else Some (TyUnit,following)) = Some (ret,rest)"
  using assms
  by (subst (asm) read_type.simps(2); auto simp: token_name_def Option.bind_eq_Some_conv map_option_eq_Some
        split: list.splits option.splits prod.splits lexeme.splits lex_kind.splits delim.splits if_splits
        del: read_type.simps)


lemma identifier_does_not_start_with_apostrophe:
  "printed_identifier s \<Longrightarrow> hd s \<noteq> CHR 0x27"
  unfolding printed_identifier_def simple_identifier_def
  by (cases s; auto simp: lx_name_start_def)

lemma read_source_lifetime:
  assumes input: "source_token_valid tab token" and read: "read_lifetime tab token = Some a"
  obtains s where "token = Atom NameTok (CHR 0x27 # s)" "reference_lifetime_valid tab (Some (s,a))"
proof (cases token)
  case (Group d body)
  then show ?thesis using read by simp
next
  case (Atom k word)
  with read input have kind: "k = NameTok" using input
    by (cases k; simp add: source_token_valid_def)
  have quote: "hd word = CHR 0x27" "word \<noteq> []" using read unfolding Atom kind
    by (cases word; simp split: if_splits)+
  have life: "printed_lifetime word" using input quote(1) unfolding Atom kind source_token_valid_def
    by (simp only: lexer_identifiers.simps; blast dest: identifier_does_not_start_with_apostrophe)
  obtain s where s: "word = CHR 0x27 # s" "printed_identifier s" using life unfolding printed_lifetime_def by blast
  have token: "token = Atom NameTok (CHR 0x27 # s)" unfolding Atom kind s(1) ..
  have known: "symbol tab s \<noteq> None" using input unfolding token by (simp add: source_token_valid_def)
  have "reference_lifetime_valid tab (Some (s,a))"
    using read[unfolded token] s(2) known by (simp only: reference_lifetime_valid_def option.case prod.case simp_thms)
  then show ?thesis by (rule that[OF token])
qed

lemma source_after_type_mut:
  assumes mutation: "take_mut ts = (m,rest)" and source: "list_all (source_token_valid tab) ts"
  shows "list_all (source_token_valid tab) rest \<and> (m = Mut \<longrightarrow> symbol tab ''mut'' \<noteq> None)"
proof (cases ts)
  case Nil
  show ?thesis using mutation source unfolding Nil by simp
next
  case (Cons t tail)
  show ?thesis
  proof (cases t)
    case (Atom k word)
    show ?thesis
    proof (cases "k = NameTok \<and> word = ''mut''")
      case True
      then have head: "t = Atom NameTok ''mut''" unfolding Atom by simp
      have equal: "rest = tail" "m = Mut" using mutation unfolding Cons head by simp_all
      have known: "symbol tab ''mut'' \<noteq> None" and tail: "list_all (source_token_valid tab) tail"
        using source unfolding Cons head by (simp_all add: source_token_valid_def)
      show ?thesis using known tail unfolding equal by simp
    next
      case False
      have unchanged: "take_mut ts = (Shared,ts)"
        using False unfolding Cons Atom by (cases k; simp)
      show ?thesis using unchanged mutation source by simp
    qed
  next
    case (Group d body)
    show ?thesis using mutation source unfolding Cons Group by simp
  qed
qed

lemma read_source_reference_head:
  assumes read: "read_type (Suc n) tab (ty_sym ''&'' # tail) = Some (TyRef l m t,rest)"
    and input: "list_all (source_token_valid tab) tail"
  obtains lt next_tokens where "reference_lifetime_valid tab lt" "l = map_option snd lt"
    "read_type n tab next_tokens = Some (t,rest)" "list_all (source_token_valid tab) next_tokens"
    "m = Mut \<longrightarrow> symbol tab ''mut'' \<noteq> None"
proof -
  let ?front = "case tail of [] \<Rightarrow> (None, []) | tok # more \<Rightarrow> (case read_lifetime tab tok of
       None \<Rightarrow> (None,tail) | Some a \<Rightarrow> (Some a,more))"
  obtain lt after where front: "?front = (map_option snd lt,after)"
    and valid: "reference_lifetime_valid tab lt" and after: "list_all (source_token_valid tab) after"
  proof (cases tail)
    case Nil
    show thesis by (rule that[of None "[]"]; simp add: Nil reference_lifetime_valid_def)
  next
    case (Cons tok more)
    show thesis
    proof (cases "read_lifetime tab tok")
      case None
      have unchanged: "?front = (map_option snd None,tail)"
        by (simp only: Cons list.case None option.case option.map)
      have empty: "reference_lifetime_valid tab None" by (simp add: reference_lifetime_valid_def)
      show thesis by (rule that[OF unchanged empty input])
    next
      case (Some a)
      have tok: "source_token_valid tab tok" and more: "list_all (source_token_valid tab) more"
        using input unfolding Cons by simp_all
      obtain s where valid: "reference_lifetime_valid tab (Some (s,a))"
        by (rule read_source_lifetime[OF tok Some])
      have advanced: "?front = (map_option snd (Some (s,a)),more)"
        by (simp only: Cons list.case Some option.case option.map snd_conv)
      show thesis by (rule that[OF advanced valid more])
    qed
  qed
  obtain actual more where mut: "take_mut after = (actual,more)" by (cases "take_mut after")
  have parsed: "map_option (\<lambda>(u,r). (TyRef (map_option snd lt) actual u,r)) (read_type n tab more) =
      Some (TyRef l m t,rest)"
    using read apply (subst (asm) read_type.simps(2))
    by (simp add: ty_sym_def front mut Let_def del: read_type.simps)
  obtain u r where inside: "read_type n tab more = Some (u,r)"
    using parsed by (cases "read_type n tab more"; auto split: prod.splits)
  have result: "(TyRef (map_option snd lt) actual u,r) = (TyRef l m t,rest)"
    using parsed by (simp only: inside option.map prod.case option.inject)
  have past: "l = map_option snd lt" "read_type n tab more = Some (t,rest)" "actual = m"
    using result inside by simp_all
  have extra: "list_all (source_token_valid tab) more" "m = Mut \<longrightarrow> symbol tab ''mut'' \<noteq> None"
    using source_after_type_mut[OF mut after] unfolding past(3) by simp_all
  show ?thesis by (rule that[OF valid past(1,2) extra])
qed

lemma path_type_not_reference [simp]:
  "path_type tab p ts \<noteq> TyRef l m t"
proof -
  have named: "named_type s p ts \<noteq> TyRef l m t" for s
  proof (cases ts)
    case Nil
    then show ?thesis by (simp add: named_type_def split: option.splits if_splits)
  next
    case (Cons u us)
    then show ?thesis by (cases us; simp add: named_type_def split: if_splits)
  qed
  have qualified_result: "qualified_type names p ts \<noteq> TyRef l m t" for names
  proof (cases ts)
    case Nil
    then show ?thesis by (simp add: qualified_type_def)
  next
    case (Cons u us)
    then show ?thesis by (cases us; simp add: qualified_type_def Let_def split: if_splits)
  qed
  show ?thesis
  proof (cases "path_names tab p")
    case Nil
    show ?thesis unfolding path_type_def Let_def Nil by (simp only: list.case qualified_result simp_thms)
  next
    case (Cons s names)
    show ?thesis unfolding path_type_def Let_def Cons
      by (cases names; simp only: list.case named qualified_result simp_thms)
  qed
qed

lemma read_source_atomic_reference:
  assumes read: "read_type (Suc n) tab (Atom kind word # tail) = Some (TyRef l m t,rest)"
    and input: "list_all (source_token_valid tab) (Atom kind word # tail)"
  obtains lt next_tokens where "reference_lifetime_valid tab lt" "l = map_option snd lt"
    "read_type n tab next_tokens = Some (t,rest)" "list_all (source_token_valid tab) next_tokens"
    "m = Mut \<longrightarrow> symbol tab ''mut'' \<noteq> None"
proof -
  have tail_valid: "list_all (source_token_valid tab) tail" using input by simp
  have paths: "qualified_path_type_reader n tab (Atom kind word # tail) \<noteq> Some (TyRef l m t,rest)"
  proof
    assume parse: "qualified_path_type_reader n tab (Atom kind word # tail) = Some (TyRef l m t,rest)"
    obtain p ts where ast: "TyRef l m t = path_type tab (plain_type_ids p) ts"
      using source_path_reader_type[OF parse input] by blast
    show False by (rule notE[OF path_type_not_reference ast[symmetric]])
  qed
  have shape: "kind = PunctTok \<and> (word = ''&'' \<or> word = ''&&'')"
  proof (cases kind)
    case PunctTok
    from read paths show ?thesis unfolding PunctTok
      by (subst (asm) read_type.simps(2);
          simp only: list.case lexeme.case lex_kind.case; auto split: if_splits)
  next
    case NameTok
    have no_dynamic_result:
      "word = ''dyn'' \<Longrightarrow> read_type (Suc n) tab (Atom NameTok word # tail) \<noteq> Some (TyRef l m t,rest)"
      by (subst read_type.simps(2);
          auto simp: Option.bind_eq_Some_conv map_option_eq_Some
            split: if_splits option.splits prod.splits lexeme.splits lex_kind.splits delim.splits list.splits del: read_type.simps)
    from read paths no_dynamic_result show ?thesis unfolding NameTok
      by (cases "word = ''dyn''";
          subst (asm) read_type.simps(2); auto split: if_splits del: read_type.simps)
  next
    case LiteralTok
    then show ?thesis using read by simp
  next
    case CommentTok
    then show ?thesis using read by simp
  qed
  then consider (Single) "kind = PunctTok" "word = ''&''" | (Double) "kind = PunctTok" "word = ''&&''" by blast
  then show ?thesis
  proof cases
    case Single
    have reader: "read_type (Suc n) tab (ty_sym ''&'' # tail) = Some (TyRef l m t,rest)"
      using read unfolding Single ty_sym_def .
    show ?thesis by (rule read_source_reference_head[OF reader tail_valid that])
  next
    case Double
    have bounded: "l = None \<and> m = Shared \<and> read_type n tab (ty_sym ''&'' # tail) = Some (t,rest)"
      using read unfolding Double
      apply (subst (asm) read_type.simps(2))
      by (auto simp: ty_sym_def map_option_eq_Some apfst_def del: read_type.simps split: prod.splits)
    then have inner: "l = None" "read_type n tab (ty_sym ''&'' # tail) = Some (t,rest)" "m = Shared" by simp_all
    have source: "list_all (source_token_valid tab) (ty_sym ''&'' # tail)"
      using tail_valid by (simp add: source_token_valid_def ty_sym_def)
    have lifetime: "reference_lifetime_valid tab None" by (simp add: reference_lifetime_valid_def)
    have absent: "l = map_option snd None" using inner(1) by simp
    have shared: "m = Mut \<longrightarrow> symbol tab ''mut'' \<noteq> None" using inner(3) by simp
    show ?thesis by (rule that[OF lifetime absent inner(2) source shared])
  qed
qed


private lemma reference_tree_witness:
  assumes valid: "type_path_tree_valid tab f" and lifetime: "reference_lifetime_valid tab l"
    and mode: "m = Mut \<longrightarrow> symbol tab ''mut'' \<noteq> None"
  shows "\<exists>g. type_path_tree_valid tab g \<and>
    type_path_tree_ast tab g = TyRef (map_option snd l) m (type_path_tree_ast tab f)"
proof (cases "l = None \<and> m = Shared \<and> \<not> unprefixed_type_tree f")
  case True
  obtain k l' m' child where f: "f = ReferenceTypeTree k l' m' child" using True by (cases f; auto)
  show ?thesis using True valid
    by (intro exI[of _ "ReferenceTypeTree (Suc k) l' m' child"]; simp add: f)
next
  case False
  show ?thesis using False valid lifetime mode
    by (intro exI[of _ "ReferenceTypeTree 0 l m f"]; auto)
qed

private lemma source_path_tree_dispatch:
  assumes read: "read_type (Suc n) tab tokens = Some (t,rest)"
    and source: "list_all (source_token_valid tab) tokens"
  shows "(t = TyNever \<and> list_all (source_token_valid tab) rest) \<or>
    (t = TyUnit \<and> list_all (source_token_valid tab) rest) \<or>
    (t = TyInfer \<and> symbol tab ''_'' \<noteq> None \<and> list_all (source_token_valid tab) rest) \<or>
    (\<exists>l m child word tail. tokens = Atom PunctTok word # tail \<and> t = TyRef l m child) \<or>
    (\<exists>args ret tail. tokens = token_name ''dyn'' # tail \<and> t = TyDynFn args ret) \<or>
    (\<exists>len child inner. t = square_type_ast len child \<and> whole (read_type n tab) inner = Some child \<and>
       list_all (source_token_valid tab) inner \<and> list_all (source_token_valid tab) rest) \<or>
    (\<exists>args chunks. t = TyTuple args \<and> args \<noteq> [] \<and> ty_map_options (whole (read_type n tab)) chunks = Some args \<and>
       list_all (list_all (source_token_valid tab)) chunks \<and> list_all (source_token_valid tab) rest) \<or>
    qualified_path_type_reader n tab tokens = Some (t,rest) \<or>
    (\<exists>inner. read_type n tab inner = Some (t,[]) \<and>
        list_all (source_token_valid tab) inner \<and> list_all (source_token_valid tab) rest)"
proof -
  obtain x xs where tokens: "tokens = x # xs" using read by (cases tokens; auto)
  show ?thesis
  proof (cases x)
    case (Atom kind word)
    show ?thesis
    proof (cases kind)
      case NameTok
      show ?thesis
      proof (cases "word = ''_''")
        case True
        have "t = TyInfer" "rest = xs" using read unfolding tokens Atom NameTok True by simp_all
        then show ?thesis using source unfolding tokens Atom NameTok True by (simp add: source_token_valid_def)
      next
        case False
        note not_hole = False
        show ?thesis
        proof (cases "word = ''dyn''")
          case True
          have result: "\<exists>args ret. t = TyDynFn args ret"
            using read unfolding tokens Atom NameTok True
            by (subst (asm) read_type.simps(2); auto simp: map_option_eq_Some Option.bind_eq_Some_conv
              split: list.splits option.splits lexeme.splits lex_kind.splits delim.splits prod.splits if_splits
              del: read_type.simps)
          have first: "tokens = token_name ''dyn'' # xs" unfolding tokens Atom NameTok True token_name_def ..
          show ?thesis using result first by blast
        next
          case False
          have parsed: "qualified_path_type_reader n tab tokens = Some (t,rest)"
            using read unfolding tokens Atom NameTok
            by (subst (asm) read_type.simps(2); simp only: list.case lexeme.case lex_kind.case not_hole False if_False)
          show ?thesis using parsed by blast
        qed
      qed
    next
      case PunctTok
      show ?thesis
      proof (cases "word = ''!''")
        case True
        have "t = TyNever" "rest = xs" using read unfolding tokens Atom PunctTok True by simp_all
        then show ?thesis using source unfolding tokens by simp
      next
        case False
        note not_never = False
        show ?thesis
        proof (cases "\<exists>l m child. t = TyRef l m child")
          case True
          then show ?thesis using tokens Atom PunctTok by blast
        next
          case False
          have parsed: "qualified_path_type_reader n tab tokens = Some (t,rest)"
            using read not_never False unfolding tokens Atom PunctTok
            apply (subst (asm) read_type.simps(2))
            by (auto simp: Let_def apfst_def map_option_eq_Some split: list.splits lexeme.splits option.splits prod.splits if_splits)
          show ?thesis using parsed by blast
        qed
      qed
    qed (use read in \<open>simp_all only: tokens Atom read_type.simps list.case lexeme.case lex_kind.case option.distinct\<close>)
  next
    case (Group delim body)
    show ?thesis
    proof (cases delim)
      case Curly
      then show ?thesis using read unfolding tokens Group by simp
    next
      case Square
      have inside: "list_all (source_token_valid tab) body" and tail: "list_all (source_token_valid tab) xs"
        using source unfolding tokens Group by (simp_all add: source_token_valid_def list_all_iff)
      have chunks: "list_all (list_all (source_token_valid tab)) (ty_parts (ty_sym '';'') body)"
        by (rule source_type_semicolon_parts[OF inside])
      show ?thesis
      proof (rule square_type_result[OF read[unfolded tokens Group Square]])
        fix part elem
        assume split: "ty_parts (ty_sym '';'') body = [part]"
          and parsed: "whole (read_type n tab) part = Some elem" and ast: "t = TySlice elem" and rest: "rest = xs"
        have "list_all (source_token_valid tab) part" using chunks split by simp
        moreover have "t = square_type_ast None elem" using ast by simp
        ultimately show ?thesis using parsed rest tail by blast
      next
        fix part elem size
        assume split: "\<exists>word. ty_parts (ty_sym '';'') body = [part,[Atom LiteralTok word]]"
          and parsed: "whole (read_type n tab) part = Some elem" and ast: "t = TyArray elem size" and rest: "rest = xs"
        have "list_all (source_token_valid tab) part" using chunks split by auto
        moreover have "t = square_type_ast (Some size) elem" using ast by simp
        ultimately show ?thesis using parsed rest tail by blast
      qed
    next
      case round: Round
      obtain components where components: "ty_map_options (whole (read_type n tab)) (ty_csv body) = Some components"
        and rest: "rest = xs"
        and kind: "(case components of [] \<Rightarrow> TyUnit | [u] \<Rightarrow> if ty_parts (ty_sym '','') body = [body] then u else TyTuple [u]
              | _ \<Rightarrow> TyTuple components) = t"
        using read unfolding tokens Group round by (subst (asm) read_type.simps(2); auto simp: map_option_eq_Some)
      show ?thesis
      proof (cases "t = TyUnit")
        case True
        then show ?thesis using rest source unfolding tokens by simp
      next
        case False
        have body: "list_all (source_token_valid tab) body" and rest_ok: "list_all (source_token_valid tab) rest"
          using source unfolding tokens Group rest by (simp_all add: source_token_valid_def list_all_iff)
        show ?thesis
        proof (cases "components = [t]")
          case singleton: True
          have map_length: "ty_map_options f xs = Some ys \<Longrightarrow> length xs = length ys" for f xs ys
            by (induction xs arbitrary: ys; auto simp: map_option_eq_Some split: option.splits)
          have len: "length (ty_csv body) = 1" using map_length[OF components] by (simp add: singleton)
          obtain inner where chunk: "ty_csv body = [inner]" using len by (cases "ty_csv body"; auto)
          have result: "whole (read_type n tab) inner = Some t"
            using components unfolding singleton chunk by (cases "whole (read_type n tab) inner"; simp)
          have parsed: "read_type n tab inner = Some (t,[])"
            using result unfolding whole_def[of "read_type n tab" inner]
            by (cases "read_type n tab inner"; auto split: prod.splits list.splits)
          have good: "list_all (source_token_valid tab) inner" using ty_csv_keeps_tokens[OF body] unfolding chunk by simp
          show ?thesis using parsed good rest_ok by blast
        next
          case other: False
          have tuple: "t = TyTuple components" using kind other False
            by (cases components; auto split: list.splits if_splits)
          have "components \<noteq> []" using kind False by auto
          then show ?thesis using tuple components ty_csv_keeps_tokens[OF body] rest_ok by blast
        qed
      qed
    qed
  qed
qed

lemma read_source_generic_path_tree:
  assumes read: "read_type n tab tokens = Some (t,rest)"
    and source: "list_all (source_token_valid tab) tokens"
  shows "\<exists>f. type_path_tree_valid tab f \<and> type_path_tree_ast tab f = t \<and> list_all (source_token_valid tab) rest"
  using read source
proof (induction n arbitrary: tokens t rest)
  case 0
  then show ?case by simp
next
  case (Suc n)
  have children: "\<exists>fs. list_all (type_path_tree_valid tab) fs \<and> map (type_path_tree_ast tab) fs = args"
    if "ty_map_options (whole (read_type n tab)) chunks = Some args"
      "list_all (list_all (source_token_valid tab)) chunks" for chunks args
    using that
  proof (induction chunks arbitrary: args)
    case Nil
    then show ?case by (intro exI[of _ "[]"]; simp)
  next
    case (Cons chunk chunks)
    obtain arg args' where args: "args = arg # args'"
      and whole: "whole (read_type n tab) chunk = Some arg"
      and tail: "ty_map_options (whole (read_type n tab)) chunks = Some args'"
      using Cons.prems(1) by (cases "whole (read_type n tab) chunk"; auto simp: map_option_eq_Some)
    have read: "read_type n tab chunk = Some (arg,[])"
      using whole unfolding whole_def[of "read_type n tab" chunk]
      by (cases "read_type n tab chunk"; auto split: prod.splits list.splits)
    have source: "list_all (source_token_valid tab) chunk"
      "list_all (list_all (source_token_valid tab)) chunks" using Cons.prems(2) by simp_all
    obtain f where f: "type_path_tree_valid tab f" "type_path_tree_ast tab f = arg"
      using Suc.IH[OF read source(1)] by blast
    obtain fs where fs: "list_all (type_path_tree_valid tab) fs" "map (type_path_tree_ast tab) fs = args'"
      using Cons.IH[OF tail source(2)] by blast
    show ?case using f fs by (intro exI[of _ "f # fs"]; simp add: args)
  qed
  from source_path_tree_dispatch[OF Suc.prems] show ?case
  proof (elim disjE exE conjE)
    assume "t = TyNever" "list_all (source_token_valid tab) rest"
    then show ?thesis by (intro exI[of _ NeverTypeTree]; simp)
  next
    assume "t = TyUnit" "list_all (source_token_valid tab) rest"
    then show ?thesis by (intro exI[of _ UnitTypeTree]; simp)
  next
    assume "t = TyInfer" "symbol tab ''_'' \<noteq> None" "list_all (source_token_valid tab) rest"
    then show ?thesis by (intro exI[of _ InferredTypeTree]; simp)
  next
    fix l m child word tail
    assume tokens: "tokens = Atom PunctTok word # tail" and shape: "t = TyRef l m child"
    obtain lt more where lifetime: "reference_lifetime_valid tab lt" "l = map_option snd lt"
       and parsed: "read_type n tab more = Some (child,rest)" "list_all (source_token_valid tab) more"
       and mut: "m = Mut \<longrightarrow> symbol tab ''mut'' \<noteq> None"
      by (rule read_source_atomic_reference[OF Suc.prems(1)[unfolded tokens shape] Suc.prems(2)[unfolded tokens]])
    obtain g where valid: "type_path_tree_valid tab g" and result: "type_path_tree_ast tab g = child"
      and rest: "list_all (source_token_valid tab) rest" using Suc.IH[OF parsed] by blast
    show ?thesis using reference_tree_witness[OF valid lifetime(1) mut] rest unfolding shape result lifetime(2) by blast
  next
    fix args ret tail
    assume tokens: "tokens = token_name ''dyn'' # tail" and shape: "t = TyDynFn args ret"
    obtain inside following where header: "tail = token_name ''Fn'' # Group Round inside # following"
      and parsed: "ty_map_options (whole (read_type n tab)) (ty_csv inside) = Some args"
      and result: "(if ty_starts (ty_sym ''->'') following then read_type n tab (tl following)
           else Some (TyUnit,following)) = Some (ret,rest)"
      by (rule read_source_callable_type[OF Suc.prems(1)[unfolded tokens shape]])
    have inside: "list_all (source_token_valid tab) inside" and following: "list_all (source_token_valid tab) following"
      using Suc.prems(2) unfolding tokens header by (simp_all add: source_token_valid_def list_all_iff)
    have markers: "symbol tab ''dyn'' \<noteq> None" "symbol tab ''Fn'' \<noteq> None"
      using Suc.prems(2) unfolding tokens header by (simp_all add: source_token_valid_def token_name_def)
    obtain fs where args: "list_all (type_path_tree_valid tab) fs" "map (type_path_tree_ast tab) fs = args"
      using children[OF parsed ty_csv_keeps_tokens[OF inside]] by blast
    obtain rf where rf: "type_path_tree_valid tab rf" "type_path_tree_ast tab rf = ret" "list_all (source_token_valid tab) rest"
    proof (cases "ty_starts (ty_sym ''->'') following")
      case True
      have read: "read_type n tab (tl following) = Some (ret,rest)" using result True by simp
      have more: "list_all (source_token_valid tab) (tl following)" using following by (cases following; simp)
      show thesis using Suc.IH[OF read more] that by blast
    next
      case False
      then show thesis using following result by (intro that[of UnitTypeTree]; simp)
    qed
    show ?thesis using args rf markers by (intro exI[of _ "CallableTypeTree fs rf"]; simp add: shape)
  next
    fix len child inner
    assume shape: "t = square_type_ast len child" and parsed: "whole (read_type n tab) inner = Some child"
      and good: "list_all (source_token_valid tab) inner" and tail: "list_all (source_token_valid tab) rest"
    have read: "read_type n tab inner = Some (child,[])"
      using parsed unfolding whole_def[of "read_type n tab" inner]
      by (cases "read_type n tab inner"; auto split: prod.splits list.splits)
    obtain g where g: "type_path_tree_valid tab g" "type_path_tree_ast tab g = child"
      using Suc.IH[OF read good] by blast
    show ?thesis using g tail by (intro exI[of _ "SquareTypeTree len g"]; simp add: shape)
  next
    fix args chunks
    assume shape: "t = TyTuple args" and args: "args \<noteq> []"
      and parts: "ty_map_options (whole (read_type n tab)) chunks = Some args"
        "list_all (list_all (source_token_valid tab)) chunks"
      and rest: "list_all (source_token_valid tab) rest"
    obtain fs where fs: "list_all (type_path_tree_valid tab) fs" "map (type_path_tree_ast tab) fs = args"
      using children[OF parts] by blast
    have "fs \<noteq> []" using args fs by auto
    then show ?thesis using fs rest by (intro exI[of _ "TupleTypeTree fs"]; simp add: shape)
  next
    assume read: "qualified_path_type_reader n tab tokens = Some (t,rest)"
    obtain p args chunks where p: "plain_path_valid tab p"
      and t: "t = path_type tab (plain_type_ids p) args"
      and chunks: "ty_map_options (whole (read_type n tab)) chunks = Some args"
      "list_all (list_all (source_token_valid tab)) chunks"
      and rest: "list_all (source_token_valid tab) rest"
      by (rule source_path_type_decomposition[OF read Suc.prems(2)])
    obtain fs where fs: "list_all (type_path_tree_valid tab) fs" "map (type_path_tree_ast tab) fs = args"
      using children[OF chunks] by blast
    show ?thesis using fs p rest source_plain_path_layout[OF p]
      by (intro exI[of _ "TypePathTree p fs"]; simp add: t)
  next
    fix inner
    assume read: "read_type n tab inner = Some (t,[])"
      and source: "list_all (source_token_valid tab) inner" and rest: "list_all (source_token_valid tab) rest"
    show ?thesis using Suc.IH[OF read source] rest by blast
  qed
qed

lemma closing_angle_count_bound:
  "length (closing_angle_tokens n) \<le> n"
  by (induction n rule: closing_angle_tokens.induct; simp)

lemma joined_type_prefix_weight:
  assumes "f \<in> set fs"
  shows "weight (type_prefix_tokens f) \<le> weight (type_prefix_tokens (join_type_prefixes fs))"
  using assms
proof (induction fs)
  case Nil
  then show ?case by simp
next
  case (Cons g fs)
  show ?case
  proof (cases "fs = []")
    case True
    have f: "f = g" using Cons.prems unfolding True by simp
    show ?thesis unfolding f True by simp
  next
    case False
    have layout: "weight (type_prefix_tokens (join_type_prefixes (g # fs))) =
        weight (type_prefix_tokens g) + weight (closing_angle_tokens (type_closing_count g)) +
        1 + weight (type_prefix_tokens (join_type_prefixes fs))"
      using False unfolding complete_type_prefix_tokens_def
      by (simp add: Let_def complete_type_prefix_tokens_def ty_sym_def; arith)
    from Cons.prems show ?thesis
    proof (cases "f = g")
      case True
      show ?thesis unfolding True layout by simp
    next
      case False
      have mem: "f \<in> set fs" using Cons.prems False by simp
      show ?thesis using Cons.IH[OF mem] unfolding layout by arith
    qed
  qed
qed

private lemma max_depth_under_weight:
  fixes ns :: "nat list"
  assumes "list_all (\<lambda>n. n \<le> bound) ns" and "start \<le> bound"
  shows "fold max ns start \<le> bound"
  using assms by (induction ns arbitrary: start; simp)

lemma plain_path_tokens_nonempty':
  "plain_path_valid tab p \<Longrightarrow> plain_type_tokens p \<noteq> []"
proof -
  have written: "written_path_tokens ns = [] \<longleftrightarrow> ns = []" for ns
    by (cases ns; simp split: prod.splits)
  assume "plain_path_valid tab p"
  then show "plain_type_tokens p \<noteq> []" by (cases p; simp add: written)
qed

private lemma joined_type_prefix_cost:
  assumes "f \<in> set fs"
  shows "reference_type_cost (type_prefix_tokens f) \<le> reference_type_cost (type_prefix_tokens (join_type_prefixes fs))"
  using assms
proof (induction fs)
  case Nil
  then show ?case by simp
next
  case (Cons g gs)
  show ?case
  proof (cases "gs = []")
    case True
    then show ?thesis using Cons.prems by simp
  next
    case False
    have layout: "reference_type_cost (type_prefix_tokens (join_type_prefixes (g # gs))) =
        reference_type_cost (type_prefix_tokens g) + reference_type_cost (closing_angle_tokens (type_closing_count g)) +
        2 + reference_type_cost (type_prefix_tokens (join_type_prefixes gs))"
      using False by (simp add: Let_def complete_type_prefix_tokens_def reference_type_cost_append ty_sym_def; arith)
    show ?thesis using Cons.prems Cons.IH unfolding layout by (cases "f = g"; simp; arith)
  qed
qed

lemma type_path_tree_prefix_cost:
  assumes "type_path_tree_valid tab f"
  shows "type_path_tree_depth f \<le> reference_type_cost (type_prefix_tokens (type_path_tree_prefix f))"
  using assms
proof (induction f)
  case (SquareTypeTree len child)
  have bound: "type_path_tree_depth child \<le> reference_type_cost (type_prefix_tokens (type_path_tree_prefix child))"
    using SquareTypeTree by simp
  show ?case using bound reference_type_cost_bound[of "type_prefix_tokens (type_path_tree_prefix child)", folded weight_def]
    by (cases len; simp add: ty_sym_def complete_type_prefix_tokens_def group_token_count del: ty_node_count.simps(2); arith)
next
  case (CallableTypeTree fs ret)
  let ?chunks = "map complete_type_prefix_tokens (map type_path_tree_prefix fs)"
  let ?bound = "2 * weight (join_tokens (ty_sym '','') ?chunks)"
  have small: "type_path_tree_depth child \<le> ?bound" if member: "child \<in> set fs" for child
  proof -
    have valid: "type_path_tree_valid tab child" using CallableTypeTree.prems member by (simp add: list_all_iff)
    have mem: "complete_type_prefix_tokens (type_path_tree_prefix child) \<in> set ?chunks" using member by simp
    show ?thesis using reference_type_cost_bound[of "type_prefix_tokens (type_path_tree_prefix child)", folded weight_def]
      CallableTypeTree.IH(1)[OF member valid] weight_join_contains[OF mem, of "ty_sym '',''"]
      unfolding complete_type_prefix_tokens_def weight_append by arith
  qed
  have depth: "fold max (map type_path_tree_depth fs) 0 \<le> ?bound"
    by (rule max_depth_under_weight; simp add: list_all_iff small del: map_map)
  have ret: "type_path_tree_depth ret \<le> reference_type_cost (type_prefix_tokens (type_path_tree_prefix ret))"
    using CallableTypeTree.IH(2) CallableTypeTree.prems by simp
  show ?case using depth ret
    by (simp add: callable_type_prefix_def group_token_count token_name_def ty_sym_def del: ty_node_count.simps(2); arith)
next
  case (ReferenceTypeTree count l m child)
  have valid: "type_path_tree_valid tab child" using ReferenceTypeTree.prems by simp
  have cost: "reference_type_cost (reference_ampersands n) = n" for n
    by (induction n rule: reference_ampersands.induct; simp add: ty_sym_def)
  show ?case using ReferenceTypeTree.IH[OF valid]
    unfolding type_path_tree_depth.simps type_path_tree_prefix.simps reference_run_prefix_def
      printed_type_prefix.select_convs reference_type_cost_append cost by arith
next
  case (TupleTypeTree fs)
  let ?parts = "map complete_type_prefix_tokens (map type_path_tree_prefix fs)"
  let ?bound = "2 * weight (tuple_argument_tokens ?parts)"
  have small: "type_path_tree_depth child \<le> ?bound" if member: "child \<in> set fs" for child
  proof -
    have valid: "type_path_tree_valid tab child" using TupleTypeTree.prems member by (simp add: list_all_iff)
    have mem: "complete_type_prefix_tokens (type_path_tree_prefix child) \<in> set ?parts" using member by simp
    show ?thesis using reference_type_cost_bound[of "type_prefix_tokens (type_path_tree_prefix child)", folded weight_def]
      TupleTypeTree.IH[OF member valid] weight_join_contains[OF mem, of "ty_sym '',''"]
      unfolding tuple_argument_tokens_def complete_type_prefix_tokens_def weight_append by arith
  qed
  have depth: "fold max (map type_path_tree_depth fs) 0 \<le> ?bound"
    by (rule max_depth_under_weight; simp add: list_all_iff small del: map_map)
  show ?case using depth by (simp add: tuple_type_prefix_def ty_sym_def group_token_count del: ty_node_count.simps(2); arith)
next
  case NeverTypeTree
  show ?case by (simp add: ty_sym_def)
next
  case UnitTypeTree
  then show ?case by (simp add: group_token_count ty_sym_def)
next
  case InferredTypeTree
  then show ?case by (simp add: group_token_count ty_sym_def)
next
  case (TypePathTree p ts)
  have path: "plain_path_valid tab p" and args: "list_all (type_path_tree_valid tab) ts"
    using TypePathTree.prems by simp_all
  show ?case
  proof (cases "ts = []")
    case True
    have nz: "plain_type_tokens p \<noteq> []" by (rule plain_path_tokens_nonempty'[OF path])
    have "1 \<le> reference_type_cost (plain_type_tokens p)"
    proof -
      obtain x xs where "plain_type_tokens p = x # xs" using nz by (cases "plain_type_tokens p"; auto)
      then show ?thesis by (cases x; simp add: group_token_count ty_sym_def split: if_splits)
    qed
    then show ?thesis unfolding True by (simp add: type_path_prefix_def)
  next
    case False
    let ?bound = "reference_type_cost (type_prefix_tokens (join_type_prefixes (map type_path_tree_prefix ts)))"
    have small: "type_path_tree_depth child \<le> ?bound" if child: "child \<in> set ts" for child
    proof -
      have valid: "type_path_tree_valid tab child" using args child by (simp add: list_all_iff)
      have mem: "type_path_tree_prefix child \<in> set (map type_path_tree_prefix ts)" using child by simp
      show ?thesis by (rule order_trans[OF TypePathTree.IH[OF child valid] joined_type_prefix_cost[OF mem]])
    qed
    have depth: "fold max (map type_path_tree_depth ts) 0 \<le> ?bound"
      by (rule max_depth_under_weight; simp add: list_all_iff small)
    have shape: "reference_type_cost (type_prefix_tokens (type_path_tree_prefix (TypePathTree p ts))) =
        reference_type_cost (plain_type_tokens p) + (2 + ?bound)"
      by (simp add: False generic_type_path_prefix_def Let_def reference_type_cost_append ty_sym_def)
    show ?thesis using depth unfolding shape type_path_tree_depth.simps by arith
  qed
qed

lemma type_path_tree_weight:
  assumes "type_path_tree_valid tab f"
  shows "type_path_tree_depth f \<le> 2 * weight (type_prefix_tokens (type_path_tree_prefix f))"
  using type_path_tree_prefix_cost[OF assms] reference_type_cost_bound[of "type_prefix_tokens (type_path_tree_prefix f)"]
  unfolding weight_def by arith

lemma path_tree_type_cost:
  assumes "type_path_tree_valid tab f"
  shows "type_path_tree_depth f \<le> reference_type_cost (complete_type_prefix_tokens (type_path_tree_prefix f))"
  using type_path_tree_prefix_cost[OF assms]
  unfolding complete_type_prefix_tokens_def reference_type_cost_append by arith

lemma complete_type_path_tree_weight:
  assumes "type_path_tree_valid tab f"
  shows "type_path_tree_depth f \<le> 2 * weight (complete_type_prefix_tokens (type_path_tree_prefix f))"
  using type_path_tree_weight[OF assms] unfolding complete_type_prefix_tokens_def weight_append by arith

lemma joined_type_prefix_width:
  assumes "list_all (\<lambda>f. type_prefix_steps f \<le> length (type_prefix_text f)) fs"
  shows "type_prefix_steps (join_type_prefixes fs) \<le> length (type_prefix_text (join_type_prefixes fs))"
  using assms
proof (induction fs)
  case Nil
  then show ?case by simp
next
  case (Cons f fs)
  have child: "type_prefix_steps f \<le> length (type_prefix_text f)" using Cons.prems by simp
  have rest: "type_prefix_steps (join_type_prefixes fs) \<le> length (type_prefix_text (join_type_prefixes fs))"
    by (rule Cons.IH; use Cons.prems in simp)
  have full: "complete_type_prefix_steps f \<le> length (complete_type_prefix_text f)"
    using child closing_angle_count_bound[of "type_closing_count f"]
    unfolding complete_type_prefix_steps_def complete_type_prefix_text_def by (simp; arith)
  show ?case using rest full child
    by (cases "fs = []"; simp add: Let_def; arith)
qed

private lemma tuple_type_prefix_width:
  assumes bounds: "list_all (\<lambda>f. complete_type_prefix_steps f \<le> length (complete_type_prefix_text f)) xs"
  shows "type_prefix_steps (tuple_type_prefix xs) \<le> length (type_prefix_text (tuple_type_prefix xs))"
proof (cases "length xs = 1")
  case True
  then obtain x where xs: "xs = [x]" by (cases xs; auto)
  show ?thesis using bounds unfolding xs by (simp add: tuple_type_prefix_def tuple_scan_steps_def parens_def enclosure_def)
next
  case False
  have rendered: "tuple_text (map complete_type_prefix_text xs) = parens (comma_join (map complete_type_prefix_text xs))"
    using False by (cases xs; cases "tl xs"; simp)
  have budget: "comma_list_steps complete_type_prefix_steps xs \<le> length (comma_join (map complete_type_prefix_text xs))"
    by (rule comma_list_fuel[where steps=complete_type_prefix_steps and representation=complete_type_prefix_text, OF bounds])
  show ?thesis using False budget
    unfolding tuple_type_prefix_def printed_type_prefix.select_convs rendered tuple_scan_steps_def tuple_count_map length_map
    by (simp add: parens_def enclosure_def)
qed

lemma reference_ampersands_length:
  "length (reference_ampersands k) \<le> k"
  by (induction k rule: reference_ampersands.induct; simp)

lemma type_path_tree_width:
  assumes "type_path_tree_valid tab f"
  shows "type_prefix_steps (type_path_tree_prefix f) \<le> length (type_prefix_text (type_path_tree_prefix f))"
  using assms
proof (induction f)
  case (SquareTypeTree len child)
  have bound: "type_prefix_steps (type_path_tree_prefix child) \<le>
        length (type_prefix_text (type_path_tree_prefix child))" using SquareTypeTree by simp
  have width: "complete_type_prefix_steps (type_path_tree_prefix child) \<le>
        length (complete_type_prefix_text (type_path_tree_prefix child))"
    using bound closing_angle_count_bound[of "type_closing_count (type_path_tree_prefix child)"]
    unfolding complete_type_prefix_steps_def complete_type_prefix_text_def by (simp; arith)
  show ?case
  proof (cases len)
    case None
    then show ?thesis using width by (simp add: enclosure_def)
  next
    case (Some n)
    obtain c cs where size: "decimal_text n = c # cs" using decimal_starts_digit[of n] by blast
    then show ?thesis using width unfolding Some by (simp add: enclosure_def; arith)
  qed
next
  case (CallableTypeTree fs ret)
  let ?args = "map type_path_tree_prefix fs"
  have child: "complete_type_prefix_steps (type_path_tree_prefix g) \<le>
        length (complete_type_prefix_text (type_path_tree_prefix g))" if member: "g \<in> set fs" for g
  proof -
    have valid: "type_path_tree_valid tab g" using member CallableTypeTree.prems by (simp add: list_all_iff)
    show ?thesis using CallableTypeTree.IH(1)[OF member valid] closing_angle_count_bound[of "type_closing_count (type_path_tree_prefix g)"]
      unfolding complete_type_prefix_steps_def complete_type_prefix_text_def by (simp; arith)
  qed
  have parts: "comma_list_steps complete_type_prefix_steps ?args \<le> length (comma_join (map complete_type_prefix_text ?args))"
    by (rule comma_list_fuel[where steps=complete_type_prefix_steps and representation=complete_type_prefix_text];
         simp add: list_all_iff child)
  have ret: "type_prefix_steps (type_path_tree_prefix ret) \<le> length (type_prefix_text (type_path_tree_prefix ret))"
    using CallableTypeTree.prems CallableTypeTree.IH(2) by simp
  show ?case using ret parts by (simp add: callable_type_prefix_def parens_def enclosure_def; arith)
next
  case (ReferenceTypeTree count l m child)
  have valid: "type_path_tree_valid tab child" using ReferenceTypeTree.prems by simp
  have header: "reference_header_steps l m \<le> length (reference_header_text l m)"
    by (cases l; cases m; simp add: reference_header_steps_def reference_header_text_def
              reference_lifetime_text_def split: prod.splits)
  show ?case using ReferenceTypeTree.IH[OF valid] header reference_ampersands_length[of "Suc count"]
    by (simp only: type_path_tree_prefix.simps reference_run_prefix_def printed_type_prefix.select_convs
           length_append length_replicate; arith)
next
  case (TupleTypeTree fs)
  have child: "complete_type_prefix_steps (type_path_tree_prefix g) \<le>
        length (complete_type_prefix_text (type_path_tree_prefix g))" if member: "g \<in> set fs" for g
  proof -
    have valid: "type_path_tree_valid tab g" using member TupleTypeTree.prems by (simp add: list_all_iff)
    show ?thesis using TupleTypeTree.IH[OF member valid] closing_angle_count_bound[of "type_closing_count (type_path_tree_prefix g)"]
      unfolding complete_type_prefix_steps_def complete_type_prefix_text_def by (simp; arith)
  qed
  show ?case unfolding type_path_tree_prefix.simps by (rule tuple_type_prefix_width; simp add: list_all_iff child)
next
  case NeverTypeTree
  show ?case by simp
next
  case UnitTypeTree
  then show ?case by simp
next
  case InferredTypeTree
  then show ?case by simp
next
  case (TypePathTree p ts)
  have path: "plain_path_valid tab p" and args: "list_all (type_path_tree_valid tab) ts"
    using TypePathTree.prems by simp_all
  have width: "plain_type_steps p \<le> length (plain_type_text p)"
  proof (cases p)
    case (PlainRelative ns)
    have "list_all (\<lambda>n. printed_identifier (fst n)) ns" using path unfolding PlainRelative by simp
    then show ?thesis unfolding PlainRelative plain_type_steps.simps plain_type_text.simps by (rule relative_path_fuel)
  next
    case (PlainAbsolute rt ns)
    have "list_all (\<lambda>n. printed_identifier (fst n)) ns" using path unfolding PlainAbsolute by simp
    from relative_path_fuel[OF this] show ?thesis unfolding PlainAbsolute by simp
  qed
  show ?case
  proof (cases "ts = []")
    case True
    show ?thesis using width unfolding True by (simp add: type_path_prefix_def)
  next
    case False
    have list: "list_all (\<lambda>f. type_prefix_steps f \<le> length (type_prefix_text f)) (map type_path_tree_prefix ts)"
      using TypePathTree.IH args by (auto simp: list_all_iff)
    show ?thesis using joined_type_prefix_width[OF list] width
      by (simp add: False generic_type_path_prefix_def Let_def)
  qed
qed

lemma complete_type_path_tree_width:
  assumes "type_path_tree_valid tab f"
  shows "complete_type_prefix_steps (type_path_tree_prefix f) \<le> length (complete_type_prefix_text (type_path_tree_prefix f))"
  using type_path_tree_width[OF assms] closing_angle_count_bound[of "type_closing_count (type_path_tree_prefix f)"]
  unfolding complete_type_prefix_steps_def complete_type_prefix_text_def by (simp; arith)

lemma type_path_tree_scans:
  assumes "type_path_tree_valid tab f"
  shows "scans_as (complete_type_prefix_steps (type_path_tree_prefix f))
     (complete_type_prefix_text (type_path_tree_prefix f)) (complete_type_prefix_tokens (type_path_tree_prefix f))"
proof -
  have lex: "type_prefix_lexes (type_path_tree_prefix f)" using type_path_tree_lexes[OF assms] by blast
  show ?thesis unfolding scans_as_def
    by (intro allI impI; rule scan_complete_type_prefix[OF lex]; auto simp: type_prefix_separator_def)
qed

private lemma closing_tokens_have_no_names:
  "printed_token_names_known tab (closing_angle_tokens n)"
  by (induction n rule: closing_angle_tokens.induct; simp add: printed_token_names_known_def ty_sym_def)

lemma complete_type_prefix_known:
  "printed_token_names_known tab (type_prefix_tokens f) \<Longrightarrow>
    printed_token_names_known tab (complete_type_prefix_tokens f)"
  using closing_tokens_have_no_names
  by (simp add: complete_type_prefix_tokens_def printed_token_names_known_def list_all_append)

lemma joined_type_prefix_names:
  assumes "list_all (\<lambda>f. printed_token_names_known tab (type_prefix_tokens f)) fs"
  shows "printed_token_names_known tab (type_prefix_tokens (join_type_prefixes fs))"
  using assms
proof (induction fs)
  case Nil
  show ?case by (simp add: printed_token_names_known_def)
next
  case (Cons f fs)
  have head: "printed_token_names_known tab (type_prefix_tokens f)" using Cons.prems by simp
  have rest: "printed_token_names_known tab (type_prefix_tokens (join_type_prefixes fs))"
    by (rule Cons.IH; use Cons.prems in simp)
  show ?case using rest head complete_type_prefix_known[OF head]
    by (cases "fs = []"; simp add: Let_def printed_token_names_known_def list_all_append ty_sym_def)
qed

lemma joined_type_names_known:
  "list_all (printed_token_names_known tab) chunks \<Longrightarrow>
    printed_token_names_known tab (join_tokens (ty_sym '','') chunks)"
  by (induction chunks; simp add: printed_token_names_known_def ty_sym_def list_all_append)

lemma type_path_tree_names:
  assumes "type_path_tree_valid tab f"
  shows "printed_token_names_known tab (type_prefix_tokens (type_path_tree_prefix f))"
  using assms
proof (induction f)
  case (SquareTypeTree len child)
  have names: "printed_token_names_known tab (complete_type_prefix_tokens (type_path_tree_prefix child))"
    using SquareTypeTree by (intro complete_type_prefix_known; simp)
  show ?case using names by (cases len; simp add: printed_token_names_known_def list_all_append ty_sym_def)
next
  case (CallableTypeTree fs ret)
  have children: "printed_token_names_known tab (complete_type_prefix_tokens (type_path_tree_prefix g))"
    if "g \<in> set fs" for g
    using CallableTypeTree.IH(1) CallableTypeTree.prems that by (intro complete_type_prefix_known; simp add: list_all_iff)
  have parts: "list_all (printed_token_names_known tab) (map complete_type_prefix_tokens (map type_path_tree_prefix fs))"
    by (simp add: list_all_iff children)
  have ret: "printed_token_names_known tab (type_prefix_tokens (type_path_tree_prefix ret))"
    using CallableTypeTree.IH(2) CallableTypeTree.prems by simp
  show ?case using ret joined_type_names_known[OF parts] CallableTypeTree.prems
    by (simp add: callable_type_prefix_def printed_token_names_known_def list_all_append token_name_def ty_sym_def)
next
  case (ReferenceTypeTree count l m child)
  have valid: "type_path_tree_valid tab child" and lt: "reference_lifetime_valid tab l"
    using ReferenceTypeTree.prems by simp_all
  have known: "printed_token_names_known tab (reference_lifetime_tokens l)"
    using lt unfolding reference_lifetime_tokens_def reference_lifetime_valid_def
    by (cases l; simp add: printed_token_names_known_def split: prod.splits)
  have mode: "printed_token_names_known tab (reference_mut_tokens m)"
    using ReferenceTypeTree.prems by (cases m; simp add: printed_token_names_known_def)
  have amps: "printed_token_names_known tab (reference_ampersands n)" for n
    by (induction n rule: reference_ampersands.induct; simp add: printed_token_names_known_def ty_sym_def)
  show ?case using ReferenceTypeTree.IH[OF valid] known mode amps[of "Suc count"]
    by (simp add: reference_run_prefix_def printed_token_names_known_def list_all_append)
next
  case (TupleTypeTree fs)
  have children: "printed_token_names_known tab (complete_type_prefix_tokens (type_path_tree_prefix g))"
    if "g \<in> set fs" for g
    using TupleTypeTree.IH TupleTypeTree.prems that by (intro complete_type_prefix_known; simp add: list_all_iff)
  have parts: "list_all (printed_token_names_known tab) (type_tuple_chunks (map complete_type_prefix_tokens (map type_path_tree_prefix fs)))"
    using children unfolding type_tuple_chunks_def printed_token_names_known_def by (auto simp: list_all_iff)
  from joined_type_names_known[OF parts] show ?case
    unfolding tuple_chunks_have_trailing_comma by (simp add: tuple_type_prefix_def printed_token_names_known_def)
next
  case NeverTypeTree
  show ?case by (simp add: printed_token_names_known_def ty_sym_def)
next
  case UnitTypeTree
  then show ?case by (simp add: printed_token_names_known_def)
next
  case InferredTypeTree
  then show ?case by (simp add: printed_token_names_known_def)
next
  case (TypePathTree p ts)
  have path: "plain_path_valid tab p" and args: "list_all (type_path_tree_valid tab) ts"
    using TypePathTree.prems by simp_all
  have names: "printed_token_names_known tab (plain_type_tokens p)" by (rule plain_path_tokens_known[OF path])
  show ?case
  proof (cases "ts = []")
    case True
    show ?thesis using names unfolding True by (simp add: type_path_prefix_def)
  next
    case False
    have all: "list_all (\<lambda>f. printed_token_names_known tab (type_prefix_tokens f)) (map type_path_tree_prefix ts)"
      using TypePathTree.IH args by (auto simp: list_all_iff)
    show ?thesis using names joined_type_prefix_names[OF all]
      by (simp add: False generic_type_path_prefix_def Let_def printed_token_names_known_def list_all_append ty_sym_def)
  qed
qed

lemma complete_type_path_tree_names:
  "type_path_tree_valid tab f \<Longrightarrow>
    printed_token_names_known tab (complete_type_prefix_tokens (type_path_tree_prefix f))"
  by (intro complete_type_prefix_known type_path_tree_names)

lemma no_separator_punct_in_path_tree:
  assumes "sep \<notin> {''::'', ''<'', ''>'', ''>>'', '','', ''!'', ''->'', ''&'', ''&&''}"
  shows "ty_sym sep \<notin> set (complete_type_prefix_tokens (type_path_tree_prefix f))"
proof -
  have closes: "ty_sym sep \<notin> set (closing_angle_tokens n)" for n
    using assms by (induction n rule: closing_angle_tokens.induct; simp add: ty_sym_def)
  have path: "ty_sym sep \<notin> set (plain_type_tokens p)" for p
  proof -
    have "ty_sym sep \<notin> set (written_path_tokens ns)" for ns
      using assms by (induction ns; simp add: ty_sym_def)
    then show ?thesis using assms by (cases p; simp add: ty_sym_def)
  qed
  have join: "list_all (\<lambda>f. ty_sym sep \<notin> set (type_prefix_tokens f)) fs \<Longrightarrow>
      ty_sym sep \<notin> set (type_prefix_tokens (join_type_prefixes fs))" for fs
  proof (induction fs)
    case Nil
    show ?case by simp
  next
    case (Cons f fs)
    show ?case using Cons.prems Cons.IH closes assms
      by (cases "fs = []"; simp add: complete_type_prefix_tokens_def Let_def ty_sym_def)
  qed
  have "ty_sym sep \<notin> set (type_prefix_tokens (type_path_tree_prefix f))"
  proof (induction f)
    case (SquareTypeTree len child)
    show ?case by (cases len; simp add: ty_sym_def)
  next
    case (CallableTypeTree fs ret)
    show ?case using assms CallableTypeTree.IH(2)
      by (simp add: callable_type_prefix_def ty_sym_def token_name_def)
  next
    case (ReferenceTypeTree count l m child)
    have amps: "ty_sym sep \<notin> set (reference_ampersands n)" for n
      using assms by (induction n rule: reference_ampersands.induct; simp add: ty_sym_def)
    show ?case using ReferenceTypeTree.IH amps[of "Suc count"]
      by (cases l; cases m; simp add: reference_run_prefix_def reference_lifetime_tokens_def ty_sym_def split: prod.splits)
  next
    case (TupleTypeTree fs)
    show ?case by (simp add: tuple_type_prefix_def ty_sym_def)
  next
    case NeverTypeTree
    show ?case using assms by (simp add: ty_sym_def)
  next
    case UnitTypeTree
    then show ?case by (simp add: ty_sym_def)
  next
    case InferredTypeTree
    then show ?case by (simp add: ty_sym_def)
  next
    case (TypePathTree p ts)
    have known: "list_all (\<lambda>f. ty_sym sep \<notin> set (type_prefix_tokens f)) (map type_path_tree_prefix ts)"
      using TypePathTree.IH by (simp add: list_all_iff)
    show ?case using path[of p] join[OF known] assms
      by (cases "ts = []"; simp add: type_path_prefix_def generic_type_path_prefix_def Let_def ty_sym_def)
  qed
  then show ?thesis using closes unfolding complete_type_prefix_tokens_def by simp
qed

lemma complete_path_tree_nonempty:
  assumes "type_path_tree_valid tab f"
  shows "complete_type_prefix_tokens (type_path_tree_prefix f) \<noteq> []"
  using complete_type_path_tree_weight[OF assms] by (cases f; auto)

end

end
