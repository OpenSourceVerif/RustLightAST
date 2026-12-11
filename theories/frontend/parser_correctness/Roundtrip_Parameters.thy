theory Roundtrip_Parameters
  imports Roundtrip_Compound_Types
begin

context begin

datatype parameter_head = Anonymous | Named mut string sym_id

fun parameter_pattern where
  "parameter_pattern Anonymous = PWild"
| "parameter_pattern (Named Shared name i) = PRawIdent i"
| "parameter_pattern (Named Mut name i) = PVar Mut (Raw i)"

fun parameter_head_tokens where
  "parameter_head_tokens Anonymous = [Atom NameTok ''_'']"
| "parameter_head_tokens (Named Shared name i) = [Atom NameTok name]"
| "parameter_head_tokens (Named Mut name i) = [Atom NameTok ''mut'', Atom NameTok name]"

fun parameter_head_valid where
  "parameter_head_valid tab Anonymous = True"
| "parameter_head_valid tab (Named m name i) =
   (printed_identifier name \<and> decl_name name \<and> symbol tab name = Some i)"

fun parameter_head_text where
  "parameter_head_text Anonymous = ''_''"
| "parameter_head_text (Named m name i) = mut_text m @ name"

definition parameter_tokens where
  "parameter_tokens = (\<lambda>(head,t). parameter_head_tokens head @ ty_sym '':'' # compound_type_tokens t)"

definition parameter_valid where
  "parameter_valid tab = (\<lambda>(head,t). parameter_head_valid tab head \<and> compound_type_valid tab t)"

definition parameter_text where
  "parameter_text = (\<lambda>(head,t). parameter_head_text head @ '': '' @ compound_type_text t)"

definition parameter_ast where
  "parameter_ast = (\<lambda>(head,t). (parameter_pattern head,compound_type_ast t))"

lemma read_parameter_head:
  assumes "parameter_head_valid tab head"
  shows "read_pattern (Suc fuel) tab (parameter_head_tokens head) = Some (parameter_pattern head)"
  using assms
proof (cases head)
  case Anonymous
  then show ?thesis by (simp add: ty_sym_def Let_def read_integer_range_pattern_def)
next
  case (Named m name i)
  then show ?thesis using assms by (cases m; auto simp: ty_sym_def Let_def read_integer_range_pattern_def read_lit_def decl_name_def ty_ident_def)
qed

private lemma flat_parameter_head:
  "flat_chunk (ty_sym sep) (parameter_head_tokens head)"
proof (cases head)
  case Anonymous
  then show ?thesis by (simp add: flat_chunk_def ty_sym_def)
next
  case (Named m name i)
  then show ?thesis by (cases m; simp add: flat_chunk_def ty_sym_def)
qed

private lemma read_parameter:
  assumes valid: "parameter_valid tab p" and fuel: "2 * weight (parameter_tokens p) \<le> Suc k"
  shows "read_param (Suc k) tab (parameter_tokens p) = Some (parameter_ast p)"
proof -
  obtain head t where p: "p = (head,t)" by (cases p) auto
  have head: "parameter_head_valid tab head" and ty: "compound_type_valid tab t"
    using valid by (simp_all add: p parameter_valid_def)
  have budget: "2 * weight (compound_type_tokens t) \<le> Suc k"
    using fuel unfolding p by (simp add: parameter_tokens_def; arith)
  have read: "read_type (Suc k) tab (compound_type_tokens t) = Some (compound_type_ast t,[])"
    using read_compound_type_at_boundary[OF ty budget, of "[]"] by simp
  let ?input = "[parameter_head_tokens head, compound_type_tokens t]"
  let ?colon = "ty_sym '':''"
  have split: "ty_parts ?colon (join_tokens ?colon ?input) = ?input"
  proof (rule split_angle_joined_parts)
    show "list_all (opaque_angle_chunk ?colon 0) ?input"
      using flat_chunk_angle_opaque[OF flat_parameter_head[of "'':''" head]] compound_type_opaque[OF ty, of "'':''"] by simp
    show "?input \<noteq> []" by simp
    show "ty_same_atom ?colon ?colon" by (simp add: ty_sym_def)
  qed
  have params: "parameter_tokens p = join_tokens ?colon ?input"
    unfolding p by (simp add: parameter_tokens_def)
  have "read_param (Suc k) tab (join_tokens ?colon ?input) = Some (parameter_ast p)"
    unfolding read_param_def
    by (simp only: split list.case read_parameter_head[OF head] Option.bind.simps
        whole_def read option.case prod.case
        p parameter_ast_def)
  then show ?thesis by (simp only: params)
qed

lemma opaque_parameter_before_comma:
  assumes "parameter_valid tab p"
  shows "parameter_tokens p \<noteq> [] \<and> opaque_angle_chunk (ty_sym '','') 0 (parameter_tokens p)"
proof -
  obtain head t where p: "p = (head,t)" by (cases p; auto)
  have valid: "compound_type_valid tab t" using assms unfolding p by (simp add: parameter_valid_def)
  let ?comma = "ty_sym '',''"
  have head: "opaque_angle_chunk ?comma 0 (parameter_head_tokens head)"
    by (rule flat_chunk_angle_opaque[OF flat_parameter_head])
  have colon: "opaque_angle_chunk ?comma 0 [ty_sym '':'']"
    by (rule opaque_angle_chunk_with_atom; simp add: ty_sym_def)
  have tail: "opaque_angle_chunk ?comma 0 (compound_type_tokens t)"
    by (rule compound_type_opaque[OF valid]; simp)
  have prefix: "opaque_angle_chunk ?comma 0 (parameter_head_tokens head @ [ty_sym '':''] @ compound_type_tokens t)"
    by (intro opaque_angle_chunk_append head colon tail)
  show ?thesis using prefix unfolding p parameter_tokens_def by simp
qed

lemma read_parameter_list:
  assumes valid: "list_all (parameter_valid tab) ps"
    and fuel: "2 * weight (join_tokens (ty_sym '','') (map parameter_tokens ps)) \<le> Suc k"
  shows "ty_map_options (read_param (Suc k) tab) (ty_csv (join_tokens (ty_sym '','') (map parameter_tokens ps))) =
    Some (map parameter_ast ps)"
proof -
  have "parameter_tokens p \<noteq> [] \<and> opaque_angle_chunk (ty_sym '','') 0 (parameter_tokens p)"
    if "p \<in> set ps" for p
  proof -
    have "parameter_valid tab p" using that valid by (auto simp: list_all_iff)
    then show ?thesis by (rule opaque_parameter_before_comma)
  qed
  then have flat: "list_all (\<lambda>t. t \<noteq> [] \<and> opaque_angle_chunk (ty_sym '','') 0 t) (map parameter_tokens ps)"
    by (auto simp: list_all_iff)
  have parsed: "list_all (\<lambda>p. read_param (Suc k) tab (parameter_tokens p) = Some (parameter_ast p)) ps"
    unfolding list_all_iff
  proof (intro ballI)
    fix p assume p: "p \<in> set ps"
    have member: "parameter_tokens p \<in> set (map parameter_tokens ps)" using p by simp
    have valid: "parameter_valid tab p" using valid p unfolding list_all_iff by blast
    have budget: "2 * weight (parameter_tokens p) \<le> Suc k"
      using weight_join_contains[OF member, of "ty_sym '',''"] fuel by arith
    show "read_param (Suc k) tab (parameter_tokens p) = Some (parameter_ast p)"
      by (rule read_parameter[OF valid budget])
  qed
  show ?thesis unfolding csv_of_angle_chunks[OF flat]
    by (rule read_complete_list[where reader="read_param (Suc k) tab" and encode=parameter_tokens
          and expected=parameter_ast, OF parsed])
qed

lemma parameter_text_agrees:
  assumes "parameter_valid tab (head,t)"
  shows "pattern_text_in tab True (parameter_pattern head) @ '': '' @ type_text tab (compound_type_ast t) = parameter_text (head,t)"
proof -
  have head: "parameter_head_valid tab head" and ty: "compound_type_valid tab t"
    using assms by (simp_all add: parameter_valid_def)
  have "pattern_text_in tab True (parameter_pattern head) = parameter_head_text head"
  proof (cases head)
    case Anonymous
    then show ?thesis by simp
  next
    case (Named m name i)
    then show ?thesis using head by (cases m; simp add: printed_name)
  qed
  then show ?thesis by (simp add: parameter_text_def print_compound_type[OF ty])
qed

fun parameter_head_steps where
  "parameter_head_steps (Named Mut name i) = 3"
| "parameter_head_steps _ = 1"

private lemma identifier_start:
  "printed_identifier name \<Longrightarrow> \<exists>x xs. name = x # xs \<and> \<not> lx_space x"
  by (cases name; auto simp: printed_identifier_def simple_identifier_def lx_name_start_def lx_space_def)

private lemma skip_parameter_space:
  assumes "\<not> lx_space x"
  shows "lx_scan (Suc n) (CHR '' '' # x # xs) a st = lx_scan n (x # xs) a st"
  using assms by (subst lx_scan.simps; simp add: lx_space_def del: lx_scan.simps)

lemma scan_parameter_head:
  assumes valid: "parameter_head_valid tab head"
    and delim: "c = CHR ''('' \<or> c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '':'' \<or> c = CHR '']''"
  shows "lx_scan (parameter_head_steps head + n) (parameter_head_text head @ c # rest) a st =
    lx_scan n (c # rest) (rev (parameter_head_tokens head) @ a) st"
  using valid
proof (cases head)
  case Anonymous
  have ident: "printed_identifier ''_''"
    by (simp add: printed_identifier_def simple_identifier_def lx_name_start_def lx_name_char_def)
  show ?thesis unfolding Anonymous
    using scan_printed_identifier_at_separator[OF ident delim, of n rest a st]
    by (simp only: parameter_head_tokens.simps parameter_head_steps.simps parameter_head_text.simps
        One_nat_def add_Suc add_0 rev.simps append_Cons append_Nil)
next
  case (Named m name i)
  have name: "printed_identifier name" using Named valid by simp
  show ?thesis
  proof (cases m)
    case Shared
    show ?thesis unfolding Named Shared
      using scan_printed_identifier_at_separator[OF name delim, of n rest a st]
      by (simp only: parameter_head_tokens.simps parameter_head_steps.simps parameter_head_text.simps
          mut_text.simps One_nat_def add_Suc add_0 rev.simps append_Cons append_Nil)
  next
    case Mut
    obtain first suffix where shape: "name = first # suffix" and ns: "\<not> lx_space first"
      using identifier_start[OF name] by blast
    let ?text = "name @ c # rest"
    have skip: "lx_scan (Suc (Suc n)) (CHR '' '' # ?text) (Atom NameTok ''mut'' # a) st =
        lx_scan (Suc n) ?text (Atom NameTok ''mut'' # a) st"
      using skip_parameter_space[OF ns, of "Suc n" "suffix @ c # rest" "Atom NameTok ''mut'' # a" st]
      by (simp only: shape append_Cons)
    have keyword: "printed_identifier ''mut''"
      by (simp add: printed_identifier_def simple_identifier_def lx_name_start_def lx_name_char_def)
    have space: "CHR '' '' = CHR ''('' \<or> CHR '' '' = CHR '' '' \<or> CHR '' '' = CHR '')'' \<or>
        CHR '' '' = CHR '';'' \<or> CHR '' '' = CHR '','' \<or> CHR '' '' = CHR '':''" by simp
    have read_mut: "lx_scan (Suc (Suc (Suc n))) (''mut '' @ ?text) a st =
        lx_scan (Suc (Suc n)) (CHR '' '' # ?text) (Atom NameTok ''mut'' # a) st"
      using scan_printed_identifier[OF keyword space, of "Suc (Suc n)" "?text" a st]
      by (simp only: append_Cons append_Nil)
    have read_name: "lx_scan (Suc n) ?text (Atom NameTok ''mut'' # a) st =
        lx_scan n (c # rest) (Atom NameTok name # Atom NameTok ''mut'' # a) st"
      by (rule scan_printed_identifier_at_separator[OF name delim])
    have fuel: "3 + n = Suc (Suc (Suc n))" by simp
    show ?thesis unfolding Named Mut
      using trans[OF read_mut trans[OF skip read_name]]
      by (simp only: parameter_head_tokens.simps parameter_head_steps.simps parameter_head_text.simps
          mut_text.simps fuel rev.simps append_Cons append_Nil append_assoc)
  qed
qed

definition parameter_steps where
  "parameter_steps = (\<lambda>(head,t). parameter_head_steps head + 2 + compound_type_steps t)"

lemma parameter_nonspace:
  assumes "parameter_valid tab p"
  shows "\<exists>c cs. parameter_text p = c # cs \<and> \<not> lx_space c"
proof -
  obtain head t where p: "p = (head,t)" by (cases p) auto
  have "parameter_head_valid tab head" using assms unfolding p parameter_valid_def by simp
  then have "\<exists>c cs. parameter_head_text head = c # cs \<and> \<not> lx_space c"
  proof (cases head)
    case Anonymous
    then show ?thesis by (simp add: lx_space_def)
  next
    case (Named m name i)
    with assms p have "printed_identifier name" by (simp add: parameter_valid_def)
    from identifier_start[OF this] show ?thesis unfolding Named by (cases m; auto simp: lx_space_def)
  qed
  then show ?thesis unfolding p parameter_text_def by auto
qed

lemma scan_parameter:
  assumes valid: "parameter_valid tab p" and split: "c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '','' \<or> c = CHR '';'' \<or> c = CHR '']''"
  shows "lx_scan (parameter_steps p + n) (parameter_text p @ c # rest) a st =
      lx_scan n (c # rest) (rev (parameter_tokens p) @ a) st"
proof -
  obtain head t where p: "p = (head,t)" by (cases p) auto
  have head: "parameter_head_valid tab head" and ty: "compound_type_valid tab t"
    using valid by (simp_all add: p parameter_valid_def)
  let ?text = "compound_type_text t"
  let ?n = "compound_type_steps t + n"
  let ?tail = "?text @ c # rest"
  let ?acc = "rev (parameter_head_tokens head) @ a"
  obtain x xs where x: "?text = x # xs" and ns: "\<not> lx_space x"
    using compound_type_start[OF ty] by blast
  have colon_boundary: "CHR '':'' = CHR ''('' \<or> CHR '':'' = CHR '' '' \<or> CHR '':'' = CHR '')'' \<or>
      CHR '':'' = CHR '';'' \<or> CHR '':'' = CHR '','' \<or> CHR '':'' = CHR '':'' \<or> CHR '':'' = CHR '']''" by simp
  have read_head: "lx_scan (parameter_head_steps head + Suc (Suc ?n))
       (parameter_head_text head @ '': '' @ ?tail) a st =
       lx_scan (Suc (Suc ?n)) ('': '' @ ?tail) ?acc st"
    using scan_parameter_head[OF head colon_boundary, of "Suc (Suc ?n)" "CHR '' '' # ?tail" a st]
    by (simp only: append_assoc append_Cons append_Nil)
  have colon: "lx_scan (Suc (Suc ?n)) ('': '' @ ?tail) ?acc st =
      lx_scan (Suc ?n) (CHR '' '' # ?tail) (ty_sym '':'' # ?acc) st"
    by (subst lx_scan.simps; simp add: lx_next_def lx_space_def lx_name_start_def lx_digit_def lx_punctuation_def
      lx_delim_def ty_sym_def spelling_view_def Let_def del: lx_scan.simps)
  have skip: "lx_scan (Suc ?n) (CHR '' '' # ?tail) (ty_sym '':'' # ?acc) st =
      lx_scan ?n ?tail (ty_sym '':'' # ?acc) st"
    using skip_parameter_space[OF ns, of ?n "xs @ c # rest" "ty_sym '':'' # ?acc" st]
    by (simp only: x append_Cons)
  have ending: "c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '','' \<or> c = CHR '';'' \<or> c = CHR '']''" using split by blast
  have read_type: "lx_scan ?n ?tail (ty_sym '':'' # ?acc) st =
      lx_scan n (c # rest) (rev (compound_type_tokens t) @ ty_sym '':'' # ?acc) st"
    by (rule scans[OF compound_type_lexes[OF ty]]; use ending in blast)
  have fuel: "parameter_head_steps head + 2 + compound_type_steps t + n =
     parameter_head_steps head + Suc (Suc ?n)" by simp
  show ?thesis unfolding p parameter_steps_def parameter_text_def parameter_tokens_def
    using trans[OF read_head trans[OF colon trans[OF skip read_type]]]
    by (simp only: prod.case fuel append_assoc rev_append rev.simps append_Cons append_Nil)
qed

fun parameter_list_steps where
  "parameter_list_steps [] = 0"
| "parameter_list_steps (p # ps) = parameter_steps p +
    (if ps = [] then 0 else 2 + parameter_list_steps ps)"

private lemma scan_parameter_comma:
  "lx_scan (Suc n) (CHR '','' # s) a st = lx_scan n s (ty_sym '','' # a) st"
  by (cases s; subst lx_scan.simps; simp add: lx_space_def lx_next_def lx_punctuation_def lx_delim_def
      lx_name_start_def lx_digit_def spelling_view_def Let_def ty_sym_def del: lx_scan.simps)

lemma scan_parameter_list:
  assumes "list_all (parameter_valid tab) ps"
  shows "lx_scan (parameter_list_steps ps + n) (comma_join (map parameter_text ps) @ CHR '')'' # rest) a st =
    lx_scan n (CHR '')'' # rest) (rev (join_tokens (ty_sym '','') (map parameter_tokens ps)) @ a) st"
  using assms
proof (induction ps arbitrary: a n)
  case Nil
  then show ?case by (simp add: comma_join_def del: lx_scan.simps)
next
  case (Cons p ps)
  have current: "parameter_valid tab p" and remain: "list_all (parameter_valid tab) ps"
    using Cons.prems by simp_all
  show ?case
  proof (cases ps)
    case Nil
    then show ?thesis using scan_parameter[OF current, of "CHR '')''" n rest a st]
      by (simp add: comma_join_def del: lx_scan.simps)
  next
    case (Cons next_param more)
    let ?text = "comma_join (map parameter_text ps)"
    let ?tokens = "join_tokens (ty_sym '','') (map parameter_tokens ps)"
    let ?n = "parameter_list_steps ps + n"
    let ?acc = "rev (parameter_tokens p) @ a"
    have next_valid: "parameter_valid tab next_param" using remain unfolding Cons by simp
    obtain x xs where shape: "parameter_text next_param = x # xs" and ns: "\<not> lx_space x"
      using parameter_nonspace[OF next_valid] by blast
    obtain tail_text where next_text: "?text = x # tail_text"
      unfolding Cons comma_join_def using shape by (cases more; fastforce simp: Let_def)
    have prev: "lx_scan (parameter_steps p + Suc (Suc ?n))
        (parameter_text p @ CHR '','' # CHR '' '' # ?text @ CHR '')'' # rest) a st =
        lx_scan (Suc (Suc ?n)) (CHR '','' # CHR '' '' # ?text @ CHR '')'' # rest) ?acc st"
      using scan_parameter[OF current, of "CHR '',''" "Suc (Suc ?n)" "CHR '' '' # ?text @ CHR '')'' # rest" a st]
      by (simp only: simp_thms)
    have separator: "lx_scan (Suc (Suc ?n)) (CHR '','' # CHR '' '' # ?text @ CHR '')'' # rest) ?acc st =
       lx_scan ?n (?text @ CHR '')'' # rest) (ty_sym '','' # ?acc) st"
      using skip_parameter_space[OF ns, of ?n "tail_text @ CHR '')'' # rest" "ty_sym '','' # ?acc" st]
      by (simp only: scan_parameter_comma next_text append_Cons)
    have out: "lx_scan (parameter_steps p + Suc (Suc ?n))
        (parameter_text p @ CHR '','' # CHR '' '' # ?text @ CHR '')'' # rest) a st =
      lx_scan n (CHR '')'' # rest) (rev ?tokens @ ty_sym '','' # ?acc) st"
      using trans[OF prev trans[OF separator Cons.IH[OF remain, of n "ty_sym '','' # ?acc"]]] by assumption
    show ?thesis
      using out
      by (simp add: Cons comma_join_def add.assoc rev_append del: lx_scan.simps)
  qed
qed

private lemma parameter_steps_bound:
  assumes valid: "parameter_valid tab p"
  shows "parameter_steps p \<le> length (parameter_text p)"
proof -
  obtain head t where p: "p = (head,t)" by (cases p) auto
  have head: "parameter_head_valid tab head" and ty: "compound_type_valid tab t"
    using valid by (simp_all add: p parameter_valid_def)
  have step_head: "parameter_head_steps head \<le> length (parameter_head_text head)"
  proof (cases head)
    case Anonymous
    then show ?thesis by simp
  next
    case (Named m name i)
    then have "printed_identifier name" using head by simp
    from identifier_start[OF this] show ?thesis unfolding Named by (cases m; auto)
  qed
  show ?thesis using step_head compound_type_text_fuel[OF ty]
    by (simp add: p parameter_steps_def parameter_text_def)
qed

lemma parameter_list_steps_bound:
  assumes "list_all (parameter_valid tab) ps"
  shows "parameter_list_steps ps \<le> length (comma_join (map parameter_text ps))"
  using assms
proof (induction ps)
  case Nil
  then show ?case by (simp add: comma_join_def)
next
  case (Cons p ps)
  have p: "parameter_valid tab p" and ps: "list_all (parameter_valid tab) ps"
    using Cons.prems by simp_all
  show ?case using parameter_steps_bound[OF p] Cons.IH[OF ps]
    by (cases ps; simp add: comma_join_def; arith)
qed

lemma parameter_list_text_agrees:
  assumes "list_all (parameter_valid tab) ps"
  shows "map (\<lambda>(p,t). pattern_text_in tab True p @ '': '' @ type_text tab t) (map parameter_ast ps) =
    map parameter_text ps"
  using assms
proof (induction ps)
  case Nil
  then show ?case by simp
next
  case (Cons p ps)
  obtain head t where p: "p = (head,t)" by (cases p) auto
  have current: "parameter_valid tab (head,t)" and rest: "list_all (parameter_valid tab) ps"
    using Cons.prems by (simp_all add: p)
  show ?case
    unfolding p using Cons.IH[OF rest] parameter_text_agrees[OF current]
    by (simp only: list.map parameter_ast_def prod.case)
qed

fun source_parameter_head where
  "source_parameter_head PWild = True"
| "source_parameter_head (PRawIdent i) = True"
| "source_parameter_head (PVar m x) = (m = Mut \<and> (\<exists>i. x = Raw i))"
| "source_parameter_head _ = False"

private lemma grouped_pattern_source:
  "source_token_valid tab (Group Round args) \<Longrightarrow> list_all (source_token_valid tab) args"
  by (simp add: source_token_valid_def list_all_iff)

private lemma make_parameter_head_known:
  assumes decl: "decl_name name" "symbol tab name = Some i" and src: "source_token_valid tab (Atom NameTok name)"
    and mode: "m = Mut \<Longrightarrow> source_token_valid tab (Atom NameTok ''mut'')"
  shows "parameter_head_valid tab (Named m name i)"
    "printed_token_names_known tab (parameter_head_tokens (Named m name i))"
proof -
  have take: "take_name tab [Atom NameTok name] = Some (i,[])" using decl by simp
  have lexer: "list_all lexer_identifiers [Atom NameTok name]"
    using source_tokens_are_lexed[of tab "[Atom NameTok name]"] src by simp
  obtain s where "name = s" "printed_identifier s"
    using read_source_declared_name[OF take lexer] by auto
  then show "parameter_head_valid tab (Named m name i)" using decl by simp
  show "printed_token_names_known tab (parameter_head_tokens (Named m name i))"
    using src mode by (cases m; simp_all add: printed_token_names_known_def source_token_valid_def)
qed

definition other_pattern_reader where
  "other_pattern_reader tab n parse ts =
    (case split_plain (ty_sym ''@'') ts of
         (lhs, _ # rhs) \<Rightarrow> do {
           p \<leftarrow> parse lhs; q \<leftarrow> parse rhs;
           case p of PRawIdent n \<Rightarrow> Some (PAt Shared (Raw n) q)
             | PVar m n \<Rightarrow> Some (PAt m n q) | _ \<Rightarrow> None
         }
       | _ \<Rightarrow> (case read_path tab ts of
           Some (p, []) \<Rightarrow> Some (PCtor (source_path p) None)
         | Some (p, [Group Round args]) \<Rightarrow> map_option (PCtor (source_path p) \<circ> Some) (ty_map_options parse (ty_csv args))
         | Some (p, [Group Curly args]) \<Rightarrow>
             (let fields = ty_csv args; rest = (fields \<noteq> [] \<and> last fields = [ty_sym ''..'']);
                  field = (\<lambda>tokens. do {
                    (n, more) \<leftarrow> take_name tab tokens;
                    if more = [] then Some (n, PRawIdent n)
                    else if ty_starts (ty_sym '':'') more then map_option (Pair n) (parse (tl more))
                    else None
                  })
              in map_option (\<lambda>fs. PStruct (source_path p) fs rest)
                   (ty_map_options field (if rest then butlast fields else fields)))
         | Some (p, suffix) \<Rightarrow> do {
             (ts, tail) \<leftarrow> generic_args n tab suffix;
             if ts = [] \<or> \<not> ty_starts (ty_sym ''::'') tail then None
             else map_option (PAssocUnit (source_path p) ts) (whole (take_name tab) (tl tail))
           }
         | None \<Rightarrow> None))"

private lemma other_pattern_not_head:
  assumes head: "source_parameter_head p"
  shows "other_pattern_reader tab n parse ts \<noteq> Some p"
  using head
proof -
  obtain lhs tail where split: "split_plain (ty_sym ''@'') ts = (lhs,tail)"
    by (cases "split_plain (ty_sym ''@'') ts"; simp)
  show ?thesis
  proof (cases tail)
    case (Cons m rhs)
    then show ?thesis using head unfolding other_pattern_reader_def split
      by (auto simp: Option.bind_eq_Some_conv split: pat.splits)
  next
    case Nil
    have assoc: "(do {
             (ts, tail) \<leftarrow> generic_args n tab suffix;
             if ts = [] \<or> \<not> ty_starts (ty_sym ''::'') tail then None
             else map_option (PAssocUnit (source_path ids) ts) (whole (take_name tab) (tl tail))
           }) \<noteq> Some p" for ids suffix
      using head by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some split: if_splits prod.splits)
    show ?thesis using head unfolding other_pattern_reader_def split Nil
      by (auto simp: Let_def assoc map_option_eq_Some comp_def split: option.splits prod.splits
           list.splits lexeme.splits delim.splits)
  qed
qed

private lemma source_pattern_outer_head:
  assumes read: "read_pattern (Suc n) tab ts = Some p" and valid: "source_parameter_head p"
  shows "(\<exists>s. ts = [Atom NameTok s] \<and>
        ((s = ''_'' \<and> p = PWild) \<or>
          (decl_name s \<and> (\<exists>i. symbol tab s = Some i \<and> p = PRawIdent i)))) \<or>
    (\<exists>s i. ts = [Atom NameTok ''mut'', Atom NameTok s] \<and> decl_name s \<and>
        symbol tab s = Some i \<and> p = PVar Mut (Raw i)) \<or>
    (\<exists>args. ts = [Group Round args] \<and> read_pattern n tab args = Some p)"
proof -
  have kinds: "p = PWild \<or> (\<exists>i. p = PRawIdent i) \<or> (\<exists>i. p = PVar Mut (Raw i))"
    using valid by (cases p; auto split: mut.splits ident.splits)
  have nots: "p \<noteq> POr ps" "p \<noteq> PTuple qs" "p \<noteq> PLit lit" "p \<noteq> PRef m arg"
    "p \<noteq> PAt m j x" "p \<noteq> PCtor path opt" "p \<noteq> PStruct path fs r" "p \<noteq> PAssocUnit path t k"
    for ps qs lit m arg j x path opt fs r t k using kinds by auto
  have not_range: "read_integer_range_pattern xs \<noteq> Some p" for xs
    using kinds unfolding read_integer_range_pattern_def
    by (auto simp: Let_def Option.bind_eq_Some_conv split: prod.splits list.splits if_splits)
  have other: "other_pattern_reader tab n (read_pattern n tab) xs \<noteq> Some p" for xs
    by (rule other_pattern_not_head[OF valid])
  show ?thesis
    using read
    apply (subst (asm) read_pattern.simps(2))
    apply (fold other_pattern_reader_def)
    by (auto simp: Let_def map_option_eq_Some Option.bind_eq_Some_conv comp_def other not_range
         simp del: read_pattern.simps
         dest: nots[THEN notE]
         split: if_splits list.splits prod.splits option.splits lexeme.splits lex_kind.splits delim.splits)

qed

lemma read_source_parameter_head:
  assumes "read_pattern n tab ts = Some p" "list_all (source_token_valid tab) ts" "source_parameter_head p"
  shows "\<exists>head. parameter_head_valid tab head \<and> parameter_pattern head = p \<and>
        printed_token_names_known tab (parameter_head_tokens head)"
  using assms
proof (induction n arbitrary: ts p)
  case 0
  then show ?case by simp
next
  case (Suc n)
  from source_pattern_outer_head[OF Suc.prems(1,3)] consider
    (Wild) s where "ts = [Atom NameTok s]" "s = ''_''" "p = PWild"
  | (Binding) s i where "ts = [Atom NameTok s]" "decl_name s" "symbol tab s = Some i" "p = PRawIdent i"
  | (Mutable) s i where "ts = [Atom NameTok ''mut'', Atom NameTok s]" "decl_name s"
      "symbol tab s = Some i" "p = PVar Mut (Raw i)"
  | (Grouped) args where "ts = [Group Round args]" "read_pattern n tab args = Some p"
    by blast
  then show ?case
  proof cases
    case (Wild s)
    note ts = Wild(1)
    have wild: "s = ''_'' \<and> p = PWild" using Wild(2,3) by simp
    have src: "source_token_valid tab (Atom NameTok s)" using Suc.prems(2) unfolding ts by simp
    show ?thesis using src wild
      by (intro exI[of _ Anonymous]; simp add: source_token_valid_def printed_token_names_known_def)
  next
    case (Binding s i)
    note ts = Binding(1)
    note name = Binding(2)
    note id = Binding(3,4)
    have src: "source_token_valid tab (Atom NameTok s)" using Suc.prems(2) unfolding ts by simp
    have result: "parameter_head_valid tab (Named Shared s i)"
      "printed_token_names_known tab (parameter_head_tokens (Named Shared s i))"
      by (rule make_parameter_head_known[OF name id(1) src]; simp)+
    show ?thesis unfolding id(2) using result by (intro exI[of _ "Named Shared s i"]; simp)
  next
    case (Mutable s i)
    note ts = Mutable(1)
    note name = Mutable(2,3,4)
    have src: "source_token_valid tab (Atom NameTok s)" "source_token_valid tab (Atom NameTok ''mut'')"
      using Suc.prems(2) unfolding ts by simp_all
    have result: "parameter_head_valid tab (Named Mut s i)"
      "printed_token_names_known tab (parameter_head_tokens (Named Mut s i))"
      by (rule make_parameter_head_known[OF name(1,2) src(1)]; use src(2) in simp)+
    show ?thesis unfolding name(3) using result by (intro exI[of _ "Named Mut s i"]; simp)
  next
    case (Grouped args)
    note ts = Grouped(1)
    note read = Grouped(2)
    have src: "source_token_valid tab (Group Round args)" using Suc.prems(2) unfolding ts by simp
    show ?thesis by (rule Suc.IH[OF read grouped_pattern_source[OF src] Suc.prems(3)])
  qed
qed

definition source_parameter_supported where
  "source_parameter_supported pair =
      (case pair of (p,t) \<Rightarrow> source_parameter_head p \<and> source_compound_type t)"

lemma read_source_parameter_form:
  assumes read: "read_param n tab ts = Some target"
    and source: "list_all (source_token_valid tab) ts" and supported: "source_parameter_supported target"
  shows "\<exists>f. parameter_valid tab f \<and> parameter_ast f = target \<and>
    printed_token_names_known tab (parameter_tokens f)"
proof -
  obtain p ty where target: "target = (p,ty)" by (cases target; auto)
  have good: "source_parameter_head p" "source_compound_type ty"
    using supported unfolding source_parameter_supported_def target by simp_all
  obtain lhs rhs where parts: "ty_parts (ty_sym '':'') ts = [lhs,rhs]"
    and pattern: "read_pattern n tab lhs = Some p" and type: "whole (read_type n tab) rhs = Some ty"
    using read unfolding read_param_def target
    by (cases "ty_parts (ty_sym '':'') ts"; auto simp: Option.bind_eq_Some_conv split: list.splits)
  have each: "list_all (list_all (source_token_valid tab)) (ty_parts (ty_sym '':'') ts)"
    unfolding ty_parts_def by (rule ty_split_keeps_tokens[OF source]; simp)
  have inputs: "list_all (source_token_valid tab) lhs" "list_all (source_token_valid tab) rhs"
    using each unfolding parts by simp_all
  obtain h where h: "parameter_head_valid tab h" "parameter_pattern h = p"
    "printed_token_names_known tab (parameter_head_tokens h)"
    using read_source_parameter_head[OF pattern inputs(1) good(1)] by blast
  have parse: "read_type n tab rhs = Some (ty,[])"
    using type unfolding whole_def by (auto split: option.splits prod.splits list.splits)
  obtain f where f: "compound_type_valid tab f" "compound_type_ast f = ty"
    using read_source_compound_type[OF parse inputs(2) good(2)] by blast
  show ?thesis
    using h f compound_type_names_known[OF f(1)] unfolding target
    by (intro exI[of _ "(h,f)"]; simp add: parameter_valid_def parameter_ast_def parameter_tokens_def
         printed_token_names_known_def list_all_append ty_sym_def)
qed

lemma read_source_parameter_list:
  assumes read: "ty_map_options (read_param n tab) (ty_csv body) = Some args"
    and source: "list_all (source_token_valid tab) body"
    and supported: "list_all source_parameter_supported args"
  shows "\<exists>ps. list_all (\<lambda>p. parameter_valid tab p \<and> printed_token_names_known tab (parameter_tokens p)) ps \<and>
    map parameter_ast ps = args"
proof (rule shaped_reader_list_images[OF read ty_csv_keeps_tokens[OF source] supported])
  fix ts target
  assume source: "list_all (source_token_valid tab) ts"
    and supported: "source_parameter_supported target" and read: "read_param n tab ts = Some target"
  show "\<exists>f. (parameter_valid tab f \<and> printed_token_names_known tab (parameter_tokens f)) \<and> parameter_ast f = target"
    using read_source_parameter_form[OF read source supported] by blast
qed

lemma parameter_list_tokens_known:
  assumes "list_all (printed_token_names_known tab) ts"
  shows "printed_token_names_known tab (join_tokens (ty_sym '','') ts)"
  using assms
  by (induction ts; simp add: printed_token_names_known_def ty_sym_def list_all_append)

end
end
