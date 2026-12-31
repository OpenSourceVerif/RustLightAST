theory Roundtrip_Binding_Patterns
  imports Roundtrip_Plain_Splits
begin

datatype printed_binding_pattern =
    BindingHead parameter_head
  | BindingReference mut printed_binding_pattern
  | BindingAt mut string sym_id printed_binding_pattern

context begin

private lemma split_no_pattern_bar:
  assumes absent: "ty_sym ''|'' \<notin> set tokens" and nonempty: "tokens \<noteq> []"
  shows "split_delimited (ty_sym ''|'') tokens = [tokens]"
  using assms
proof (induction tokens)
  case Nil
  then show ?case by simp
next
  case (Cons t ts)
  have unchanged: "\<not> ty_same_atom (ty_sym ''|'') t" using Cons.prems by (cases t; auto simp: ty_sym_def)
  show ?case using Cons.IH Cons.prems unchanged by (cases ts; simp add: Let_def)
qed

lemma read_pattern_parentheses:
  assumes one: "ty_parts (ty_sym '','') tokens = [tokens]" and nonempty: "tokens \<noteq> []"
    and parsed: "read_pattern fuel tab tokens = Some p"
  shows "read_pattern (Suc fuel) tab [Group Round tokens] = Some p"
  using one[unfolded ty_sym_def] nonempty parsed
  by (subst read_pattern.simps(2);
     cases tokens; simp add: Let_def read_integer_range_pattern_def ty_sym_def
        del: read_pattern.simps(2))

lemma read_canonical_pattern_reference:
  assumes parsed: "read_pattern fuel tab [Group Round children] = Some p"
  shows "read_pattern (Suc fuel) tab (ty_sym ''&'' # (if m = Mut then [token_name ''mut''] else []) @ [Group Round children]) =
      Some (PRef m p)"
  using parsed by (cases m; simp add: Let_def read_integer_range_pattern_def ty_sym_def token_name_def)

private lemma parenthesized_pattern_has_no_bar:
  "split_delimited (ty_sym ''|'') (parameter_head_tokens head @ ty_sym ''@'' # [Group Round ts]) =
     [parameter_head_tokens head @ ty_sym ''@'' # [Group Round ts]]"
proof -
  have no_bar: "ty_sym ''|'' \<notin> set (parameter_head_tokens head @ ty_sym ''@'' # [Group Round ts])"
  proof (cases head)
    case Anonymous
    then show ?thesis by (simp add: ty_sym_def)
  next
    case (Named m s i)
    show ?thesis unfolding Named by (cases m; simp add: ty_sym_def)
  qed
  show ?thesis by (rule split_no_pattern_bar[OF no_bar]; simp)
qed

lemma read_canonical_bound_pattern:
  assumes head: "parameter_head_valid tab (Named m name i)"
    and child: "read_pattern (Suc fuel) tab [Group Round children] = Some p"
  shows "read_pattern (Suc (Suc fuel)) tab
          (parameter_head_tokens (Named m name i) @ ty_sym ''@'' # [Group Round children]) =
        Some (PAt m (Raw i) p)"
proof -
  have pat: "read_pattern (Suc fuel) tab (parameter_head_tokens (Named m name i)) =
        Some (parameter_pattern (Named m name i))"
    by (rule read_parameter_head[OF head])
  show ?thesis
    using child pat
    by (cases m; subst read_pattern.simps(2);
      simp add: parenthesized_pattern_has_no_bar[unfolded ty_sym_def] read_integer_range_pattern_def
        Let_def ty_sym_def token_name_def del: read_pattern.simps(2))
qed

fun binding_pattern_ast where
  "binding_pattern_ast (BindingHead p) = parameter_pattern p"
| "binding_pattern_ast (BindingReference m p) = PRef m (binding_pattern_ast p)"
| "binding_pattern_ast (BindingAt m s i p) = PAt m (Raw i) (binding_pattern_ast p)"

fun binding_pattern_tokens where
  "binding_pattern_tokens (BindingHead p) = parameter_head_tokens p"
| "binding_pattern_tokens (BindingReference m p) =
    ty_sym ''&'' # (if m = Mut then [token_name ''mut''] else []) @ [Group Round (binding_pattern_tokens p)]"
| "binding_pattern_tokens (BindingAt m s i p) =
    parameter_head_tokens (Named m s i) @ ty_sym ''@'' # [Group Round (binding_pattern_tokens p)]"

fun binding_pattern_text where
  "binding_pattern_text (BindingHead p) = parameter_head_text p"
| "binding_pattern_text (BindingReference m p) = ''&'' @ mut_text m @ parens (binding_pattern_text p)"
| "binding_pattern_text (BindingAt m s i p) =
     parameter_head_text (Named m s i) @ '' @ '' @ parens (binding_pattern_text p)"

fun binding_pattern_steps where
  "binding_pattern_steps (BindingHead p) = parameter_head_steps p"
| "binding_pattern_steps (BindingReference m p) =
      (if m = Mut then 5 else 3) + binding_pattern_steps p"
| "binding_pattern_steps (BindingAt m s i p) = parameter_head_steps (Named m s i) + 5 + binding_pattern_steps p"

fun binding_pattern_valid where
  "binding_pattern_valid tab (BindingHead p) = parameter_head_valid tab p"
| "binding_pattern_valid tab (BindingReference m p) = binding_pattern_valid tab p"
| "binding_pattern_valid tab (BindingAt m s i p) =
      (parameter_head_valid tab (Named m s i) \<and> binding_pattern_valid tab p)"

lemma print_binding_pattern:
  assumes "binding_pattern_valid tab p"
  shows "pattern_text_in tab nested (binding_pattern_ast p) = binding_pattern_text p"
  using assms
proof (induction p arbitrary: nested)
  case (BindingHead p)
  show ?case
  proof (cases p)
    case Anonymous
    then show ?thesis by simp
  next
    case (Named m s i)
    have good: "symbol tab s = Some i" using BindingHead.prems unfolding Named by simp
    show ?thesis unfolding Named by (cases m; simp add: printed_name[OF good])
  qed
next
  case (BindingReference m p)
  then show ?case by simp
next
  case (BindingAt m s i p)
  then show ?case by (simp add: printed_name)
qed

private lemma binding_head_nonempty: "parameter_head_tokens head \<noteq> []"
proof (cases head)
  case Anonymous
  then show ?thesis by simp
next
  case (Named m s i)
  then show ?thesis by (cases m; simp)
qed

lemma binding_pattern_nonempty: "binding_pattern_tokens p \<noteq> []"
  by (cases p; simp add: binding_head_nonempty)

lemma binding_pattern_flat:
  assumes "sep \<noteq> ''&''" "sep \<noteq> ''@''"
  shows "flat_chunk (ty_sym sep) (binding_pattern_tokens p)"
proof (cases p)
  case (BindingHead h)
  have "flat_chunk (ty_sym sep) (parameter_head_tokens h)"
  proof (cases h)
    case Anonymous
    then show ?thesis by (simp add: flat_chunk_def ty_sym_def)
  next
    case (Named m s i)
    then show ?thesis by (cases m; simp add: flat_chunk_def ty_sym_def)
  qed
  then show ?thesis unfolding BindingHead by simp
next
  case (BindingReference m t)
  then show ?thesis using assms by (cases m; simp add: flat_chunk_def ty_sym_def token_name_def)
next
  case (BindingAt m s i t)
  then show ?thesis using assms by (cases m; simp add: flat_chunk_def ty_sym_def)
qed

private lemma binding_pattern_single_csv:
  "ty_parts (ty_sym '','') (binding_pattern_tokens p) = [binding_pattern_tokens p]"
proof -
  have flat: "list_all (flat_chunk (ty_sym '','')) [binding_pattern_tokens p]"
    using binding_pattern_flat[of "'',''" p] by simp
  show ?thesis using parts_of_joined_tokens[OF _ flat] by (simp add: ty_sym_def)
qed

lemma read_binding_pattern:
  assumes "binding_pattern_valid tab p" "Suc (weight (binding_pattern_tokens p)) \<le> fuel"
  shows "read_pattern fuel tab (binding_pattern_tokens p) = Some (binding_pattern_ast p)"
  using assms
proof (induction p arbitrary: fuel)
  case (BindingHead p)
  obtain k where fuel: "fuel = Suc k" using BindingHead.prems(2) by (cases fuel; auto)
  show ?case unfolding fuel binding_pattern_tokens.simps binding_pattern_ast.simps
    using BindingHead.prems(1) by (intro read_parameter_head; simp)
next
  case (BindingReference m p)
  obtain k j where fuel: "fuel = Suc k" and k: "k = Suc j"
    using BindingReference.prems(2) by (cases fuel; cases "fuel - 1"; auto simp: ty_sym_def)
  have valid: "binding_pattern_valid tab p" using BindingReference.prems(1) by simp
  have budget: "Suc (weight (binding_pattern_tokens p)) \<le> j"
    using BindingReference.prems(2) by (cases m; simp add: fuel k ty_sym_def token_name_def weight_def)
  have grouped: "read_pattern k tab [Group Round (binding_pattern_tokens p)] = Some (binding_pattern_ast p)"
    unfolding k by (rule read_pattern_parentheses[OF binding_pattern_single_csv binding_pattern_nonempty BindingReference.IH[OF valid budget]])
  show ?case unfolding fuel binding_pattern_tokens.simps binding_pattern_ast.simps
    by (rule read_canonical_pattern_reference[OF grouped])
next
  case (BindingAt m s i p)
  obtain j where fuel: "fuel = Suc (Suc j)"
    using BindingAt.prems(2) by (cases fuel; cases "fuel - 1"; auto simp: ty_sym_def)
  have valid: "binding_pattern_valid tab p" and name: "parameter_head_valid tab (Named m s i)"
    using BindingAt.prems(1) by simp_all
  have budget: "Suc (weight (binding_pattern_tokens p)) \<le> j"
    using BindingAt.prems(2) by (cases m; simp add: fuel ty_sym_def weight_def)
  have grouped: "read_pattern (Suc j) tab [Group Round (binding_pattern_tokens p)] = Some (binding_pattern_ast p)"
    by (rule read_pattern_parentheses[OF binding_pattern_single_csv binding_pattern_nonempty BindingAt.IH[OF valid budget]])
  show ?case unfolding fuel binding_pattern_tokens.simps binding_pattern_ast.simps
    by (rule read_canonical_bound_pattern[OF name grouped])
qed

private lemma scan_pattern_ampersand:
  assumes "c \<noteq> CHR ''&''" "c \<noteq> CHR ''=''"
  shows "lx_scan (Suc n) (CHR ''&'' # c # rest) a st = lx_scan n (c # rest) (ty_sym ''&'' # a) st"
  using assms by (subst lx_scan.simps; simp add: lx_next_def lx_punctuation_def lx_space_def lx_name_start_def
       lx_digit_def lx_delim_def spelling_view_def Let_def ty_sym_def del: lx_scan.simps)

private lemma scan_mut_before_parenthesis:
  "lx_scan (Suc (Suc n)) (''mut ('' @ rest) a st =
    lx_scan n (CHR ''('' # rest) (token_name ''mut'' # a) st"
proof -
  have word: "printed_identifier ''mut''"
    by (simp add: printed_identifier_def simple_identifier_def lx_name_start_def lx_name_char_def)
  have p: "\<not> lx_space (CHR ''('')" by (simp add: lx_space_def)
  show ?thesis using scan_printed_identifier_at_separator[OF word, of "CHR '' ''" "Suc n" "CHR ''('' # rest" a st]
    by (simp only: token_name_def append_Cons append_Nil scan_space[OF p] simp_thms)
qed

private lemma scan_pattern_at_separator:
  "lx_scan (Suc (Suc (Suc n))) ('' @ ('' @ rest) a st =
    lx_scan n (CHR ''('' # rest) (ty_sym ''@'' # a) st"
proof -
  have sg: "\<not> lx_space (CHR ''@'')" "\<not> lx_space (CHR ''('')" by (simp_all add: lx_space_def)
  have sign: "lx_scan (Suc (Suc n)) (''@ ('' @ rest) a st =
      lx_scan (Suc n) ('' ('' @ rest) (ty_sym ''@'' # a) st"
    by (subst lx_scan.simps; simp add: lx_next_def lx_punctuation_def lx_space_def lx_name_start_def lx_digit_def
        lx_delim_def spelling_view_def Let_def ty_sym_def del: lx_scan.simps)
  show ?thesis using sign by (simp only: append_Cons append_Nil scan_space[OF sg(1)] scan_space[OF sg(2)])
qed

lemma scan_referenced_pattern_closed:
  assumes child: "scans_as k rendered ts"
  shows "scans_closed_piece ((if m = Mut then 5 else 3) + k) (''&'' @ mut_text m @ parens rendered)
     (ty_sym ''&'' # (if m = Mut then [token_name ''mut''] else []) @ [Group Round ts])"
proof -
  have round: "scans_closed_piece (k + 2) (parens rendered) [Group Round ts]"
    unfolding parens_def enclosure_def by (rule scan_round_closed_piece[OF child])
  show ?thesis unfolding scans_closed_piece_def
  proof (intro allI)
    fix n :: nat and c :: char and rest :: string and a :: "lexeme list" and st :: "(delim \<times> lexeme list) list"
    let ?fuel = "k + 2 + n"
    let ?child = "rendered @ CHR '')'' # c # rest"
    let ?acc = "ty_sym ''&'' # a"
    have before: "CHR ''('' \<noteq> CHR ''&''" "CHR ''('' \<noteq> CHR ''=''"
      "CHR ''m'' \<noteq> CHR ''&''" "CHR ''m'' \<noteq> CHR ''=''" by simp_all
    show "lx_scan ((if m = Mut then 5 else 3) + k + n) ((''&'' @ mut_text m @ parens rendered) @ c # rest) a st =
        lx_scan n (c # rest) (rev (ty_sym ''&'' # (if m = Mut then [token_name ''mut''] else []) @ [Group Round ts]) @ a) st"
    proof (cases m)
      case Shared
      have opener: "lx_scan (Suc ?fuel) (CHR ''&'' # CHR ''('' # ?child) a st =
          lx_scan ?fuel (CHR ''('' # ?child) ?acc st"
        by (rule scan_pattern_ampersand[OF before(1,2)])
      have cost: "(if Shared = Mut then 5 else 3) + k + n = Suc ?fuel" by (simp; arith)
      show ?thesis unfolding Shared cost
        using trans[OF opener scans_closed_piece_at[OF round, of n c rest ?acc st, unfolded parens_def enclosure_def append_Cons append_Nil append_assoc]]
        by (simp only: mut_text.simps parens_def enclosure_def append_Cons append_Nil append_assoc rev.simps mut.distinct if_False)
    next
      case Mut
      have opener: "lx_scan (Suc (Suc (Suc ?fuel))) (''&mut ('' @ ?child) a st =
          lx_scan ?fuel (CHR ''('' # ?child) (token_name ''mut'' # ?acc) st"
        using scan_mut_before_parenthesis[of ?fuel ?child ?acc st]
        by (simp only: append_Cons append_Nil scan_pattern_ampersand[OF before(3,4)])
      have cost: "(if Mut = Mut then 5 else 3) + k + n = Suc (Suc (Suc ?fuel))" by (simp; arith)
      show ?thesis unfolding Mut cost
        using trans[OF opener scans_closed_piece_at[OF round, of n c rest "token_name ''mut'' # ?acc" st,
           unfolded parens_def enclosure_def append_Cons append_Nil append_assoc]]
        by (simp only: mut_text.simps parens_def enclosure_def append_Cons append_Nil append_assoc rev.simps refl if_True)
    qed
  qed
qed

lemma scan_referenced_pattern:
  assumes child: "scans_as k rendered ts"
  shows "scans_as ((if m = Mut then 5 else 3) + k) (''&'' @ mut_text m @ parens rendered)
     (ty_sym ''&'' # (if m = Mut then [token_name ''mut''] else []) @ [Group Round ts])"
  using scan_referenced_pattern_closed[OF child] unfolding scans_as_def scans_closed_piece_def by blast

lemma scan_named_binding_pattern_closed:
  assumes head: "parameter_head_valid tab (Named m s i)" and child: "scans_as k rendered ts"
  shows "scans_closed_piece (parameter_head_steps (Named m s i) + 5 + k)
      (parameter_head_text (Named m s i) @ '' @ '' @ parens rendered)
      (parameter_head_tokens (Named m s i) @ ty_sym ''@'' # [Group Round ts])"
proof -
  let ?head = "Named m s i"
  have round: "scans_closed_piece (k + 2) (parens rendered) [Group Round ts]"
    unfolding parens_def enclosure_def by (rule scan_round_closed_piece[OF child])
  show ?thesis unfolding scans_closed_piece_def
  proof (intro allI)
    fix n :: nat and c :: char and rest :: string and a :: "lexeme list"
      and st :: "(delim \<times> lexeme list) list"
    let ?fuel = "k + 2 + n"
    let ?after = "rendered @ CHR '')'' # c # rest"
    let ?acc = "rev (parameter_head_tokens ?head) @ a"
    have prefix: "lx_scan (parameter_head_steps ?head + Suc (Suc (Suc ?fuel)))
        (parameter_head_text ?head @ '' @ ('' @ ?after) a st =
       lx_scan (Suc (Suc (Suc ?fuel))) ('' @ ('' @ ?after) ?acc st"
      using scan_parameter_head[OF head, of "CHR '' ''" "Suc (Suc (Suc ?fuel))" "''@ ('' @ ?after" a st]
      by (simp only: append_Cons append_Nil simp_thms)
    have suffix: "lx_scan (Suc (Suc (Suc ?fuel))) ('' @ ('' @ ?after) ?acc st =
        lx_scan n (c # rest) (Group Round ts # ty_sym ''@'' # ?acc) st"
      using trans[OF scan_pattern_at_separator[of ?fuel ?after ?acc st] scans_closed_piece_at[OF round, of n c rest "ty_sym ''@'' # ?acc" st,
         unfolded parens_def enclosure_def append_Cons append_Nil append_assoc]]
      by (simp only: parens_def enclosure_def append_Cons append_Nil append_assoc rev.simps)
    have cost: "parameter_head_steps ?head + 5 + k + n = parameter_head_steps ?head + Suc (Suc (Suc ?fuel))"
      by arith
    show "lx_scan (parameter_head_steps ?head + 5 + k + n)
         ((parameter_head_text ?head @ '' @ '' @ parens rendered) @ c # rest) a st =
      lx_scan n (c # rest) (rev (parameter_head_tokens ?head @ ty_sym ''@'' # [Group Round ts]) @ a) st"
      using trans[OF prefix suffix] unfolding cost
      by (simp only: parens_def enclosure_def append_Cons append_Nil append_assoc rev_append rev.simps)
  qed
qed

lemma scan_named_binding_pattern:
  assumes head: "parameter_head_valid tab (Named m s i)" and child: "scans_as k rendered ts"
  shows "scans_as (parameter_head_steps (Named m s i) + 5 + k)
      (parameter_head_text (Named m s i) @ '' @ '' @ parens rendered)
      (parameter_head_tokens (Named m s i) @ ty_sym ''@'' # [Group Round ts])"
  using scan_named_binding_pattern_closed[OF head child] unfolding scans_as_def scans_closed_piece_def by blast

lemma scan_binding_pattern:
  assumes "binding_pattern_valid tab p"
  shows "scans_as (binding_pattern_steps p) (binding_pattern_text p) (binding_pattern_tokens p)"
  using assms
proof (induction p)
  case (BindingHead p)
  have head: "parameter_head_valid tab p" using BindingHead.prems by simp
  show ?case unfolding binding_pattern_steps.simps binding_pattern_text.simps binding_pattern_tokens.simps scans_as_def
    by (intro allI impI; rule scan_parameter_head[OF head]; blast)
next
  case (BindingReference m p)
  have scan: "scans_as (binding_pattern_steps p) (binding_pattern_text p) (binding_pattern_tokens p)"
    using BindingReference.prems by (intro BindingReference.IH; simp)
  show ?case unfolding binding_pattern_steps.simps binding_pattern_text.simps binding_pattern_tokens.simps
    by (rule scan_referenced_pattern[OF scan])
next
  case (BindingAt m s i p)
  have head: "parameter_head_valid tab (Named m s i)" using BindingAt.prems by simp
  have scan: "scans_as (binding_pattern_steps p) (binding_pattern_text p) (binding_pattern_tokens p)"
    using BindingAt.prems by (intro BindingAt.IH; simp)
  show ?case unfolding binding_pattern_steps.simps binding_pattern_text.simps binding_pattern_tokens.simps
    by (rule scan_named_binding_pattern[OF head scan])
qed

fun source_binding_pattern where
  "source_binding_pattern (PRef m p) = source_binding_pattern p"
| "source_binding_pattern (PAt m x p) = ((\<exists>i. x = Raw i) \<and> source_binding_pattern p)"
| "source_binding_pattern p = source_parameter_head p"

definition native_binding_head where
  "native_binding_head p =
     ((\<exists>m c. p = PRef m c) \<or> (\<exists>m x c. p = PAt m x c) \<or> (\<exists>m x. p = PVar m x))"

lemma native_binding_shape:
  assumes read: "read_pattern (Suc fuel) tab ts = Some p"
    and core: "native_binding_head p"
  shows "(\<exists>child. ts = [Group Round child] \<and> read_pattern fuel tab child = Some p)
      \<or> (\<exists>m x i. p = PVar m x \<and> m = Mut \<and> x = Raw i)
      \<or> (\<exists>m q tail sub. ts = ty_sym ''&'' # tail \<and> take_mut tail = (m,sub) \<and>
         p = PRef m q \<and> read_pattern fuel tab sub = Some q)
      \<or> (\<exists>m x q lhs rhs left. ts = lhs @ ty_sym ''@'' # rhs \<and> p = PAt m x q \<and>
         read_pattern fuel tab lhs = Some left \<and> read_pattern fuel tab rhs = Some q \<and>
         ((m = Shared \<and> (\<exists>i. x = Raw i \<and> left = PRawIdent i)) \<or> left = PVar m x))"
proof -
  have nots: "p \<noteq> POr as" "p \<noteq> PTuple bs" "p \<noteq> PLit l" "p \<noteq> PRawIdent j" "p \<noteq> PWild"
    "p \<noteq> PCtor path opt" "p \<noteq> PStruct path fs more" "p \<noteq> PAssocUnit path xs name" "p \<noteq> PRange lo k hi"
    for as bs l j path opt fs more xs name lo k hi using core unfolding native_binding_head_def by auto
  have not_range: "read_integer_range_pattern xs \<noteq> Some p" for xs
    using nots(9) unfolding read_integer_range_pattern_def
    by (auto simp: Let_def Option.bind_eq_Some_conv split: prod.splits list.splits if_splits)
  have path_reader: "(\<exists>m x q lhs rhs left. ts = lhs @ ty_sym ''@'' # rhs \<and> p = PAt m x q \<and>
         read_pattern fuel tab lhs = Some left \<and> read_pattern fuel tab rhs = Some q \<and>
         ((m = Shared \<and> (\<exists>i. x = Raw i \<and> left = PRawIdent i)) \<or> left = PVar m x))"
    if "other_pattern_reader tab fuel (read_pattern fuel tab) ts = Some p"
  proof -
    obtain lhs tail where split: "split_plain (ty_sym ''@'') ts = (lhs,tail)" by (cases "split_plain (ty_sym ''@'') ts")
    show ?thesis
    proof (cases tail)
      case Nil
      have other: "(generic_args fuel tab suffix \<bind> (\<lambda>(xs,more).
         if xs = [] \<or> \<not> ty_starts (ty_sym ''::'') more then None
         else map_option (PAssocUnit (source_path ids) xs) (whole (take_name tab) (tl more)))) \<noteq> Some p"
        for suffix ids using nots(8)
        by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some split: if_splits prod.splits)
      show ?thesis using that unfolding other_pattern_reader_def split Nil
        by (auto simp: Let_def other map_option_eq_Some comp_def dest: nots[THEN notE]
             split: option.splits prod.splits list.splits lexeme.splits delim.splits)
    next
      case (Cons mark rhs)
      have tail: "\<exists>rest. tail = ty_sym ''@'' # rest"
        using split_plain_keeps_marker[OF split[unfolded ty_sym_def], folded ty_sym_def] unfolding Cons by simp
      have at: "mark = ty_sym ''@''" using tail unfolding Cons by simp
      have ts: "ts = lhs @ ty_sym ''@'' # rhs"
        using split_plain_reassembles[OF split[unfolded Cons]] by (simp only: at)
      note parsed = that
      obtain left q where left: "read_pattern fuel tab lhs = Some left" and right: "read_pattern fuel tab rhs = Some q"
        and node: "(case left of PRawIdent i \<Rightarrow> Some (PAt Shared (Raw i) q)
            | PVar m x \<Rightarrow> Some (PAt m x q) | _ \<Rightarrow> None) = Some p"
        using parsed unfolding other_pattern_reader_def split Cons by (auto simp: Option.bind_eq_Some_conv)
      show ?thesis
      proof (cases left)
        case (PRawIdent i)
        have main_eq: "p = PAt Shared (Raw i) q" using node unfolding PRawIdent by simp
        show ?thesis using ts left right PRawIdent main_eq by blast
      next
        case (PVar m x)
        have main_eq: "p = PAt m x q" using node unfolding PVar by simp
        show ?thesis using ts left right PVar main_eq by blast
      qed (use node in simp_all)
    qed
  qed
  have head_shapes: "(\<exists>child. ts = [Group Round child] \<and> read_pattern fuel tab child = Some p)
      \<or> (\<exists>m x i. p = PVar m x \<and> m = Mut \<and> x = Raw i)
      \<or> (\<exists>m q tail sub. ts = ty_sym ''&'' # tail \<and> take_mut tail = (m,sub) \<and>
         p = PRef m q \<and> read_pattern fuel tab sub = Some q)
      \<or> other_pattern_reader tab fuel (read_pattern fuel tab) ts = Some p"
    using read
    apply (subst (asm) read_pattern.simps(2))
    apply (fold other_pattern_reader_def)
    by (auto simp: Let_def map_option_eq_Some Option.bind_eq_Some_conv comp_def apfst_def not_range ty_sym_def
         simp del: read_pattern.simps dest: nots[THEN notE]
         split: if_splits list.splits prod.splits option.splits lexeme.splits lex_kind.splits delim.splits)
  show ?thesis
    using head_shapes path_reader by blast
qed

lemma source_pattern_is_source_binding:
  assumes "read_pattern n tab ts = Some (PVar m x)"
  shows "m = Mut \<and> (\<exists>i. x = Raw i)"
  using assms
proof (induction n arbitrary: ts)
  case 0
  then show ?case by simp
next
  case (Suc n)
  have core: "native_binding_head (PVar m x)" by (auto simp: native_binding_head_def)
  show ?case using native_binding_shape[OF Suc.prems core]
    by (auto dest: Suc.IH)
qed

lemma reference_pattern_source:
  assumes src: "list_all (source_token_valid tab) ts" and mode: "take_mut ts = (m,rest)"
  shows "list_all (source_token_valid tab) rest"
    "m = Mut \<Longrightarrow> source_token_valid tab (token_name ''mut'')"
proof -
  have "ts = (if m = Mut then [token_name ''mut''] else []) @ rest"
  proof (cases ts)
    case Nil
    then show ?thesis using mode by simp
  next
    case (Cons first remaining)
    show ?thesis
    proof (cases first)
      case (Atom k word)
      show ?thesis using mode unfolding Cons Atom
        by (cases k; auto simp: token_name_def split: if_splits)
    next
      case (Group del inner)
      show ?thesis using mode unfolding Cons Group by simp
    qed
  qed
  with src show "list_all (source_token_valid tab) rest"
    "m = Mut \<Longrightarrow> source_token_valid tab (token_name ''mut'')" by (cases m; simp_all)+
qed

lemma read_source_binding_pattern:
  assumes read: "read_pattern n tab ts = Some p" and source: "list_all (source_token_valid tab) ts"
    and pattern: "source_binding_pattern p"
  shows "\<exists>f. binding_pattern_valid tab f \<and> binding_pattern_ast f = p \<and>
      printed_token_names_known tab (binding_pattern_tokens f)"
  using assms
proof (induction n arbitrary: ts p)
  case 0
  then show ?case by simp
next
  case (Suc n)
  show ?case
  proof (cases "source_parameter_head p")
    case True
    obtain p' where forms: "parameter_head_valid tab p'" "parameter_pattern p' = p"
       "printed_token_names_known tab (parameter_head_tokens p')"
      using read_source_parameter_head[OF Suc.prems(1,2) True] by blast
    show ?thesis using forms by (intro exI[of _ "BindingHead p'"]; simp)
  next
    case False
    have core: "native_binding_head p" using Suc.prems(3) False
      by (cases p; auto simp: native_binding_head_def)
    note shapes = native_binding_shape[OF Suc.prems(1) core]
    from shapes consider
      (Grouped) body where "ts = [Group Round body]" "read_pattern n tab body = Some p"
    | (Variable) m x i where "p = PVar m x" "m = Mut" "x = Raw i"
    | (Reference) m q tail sub where "ts = ty_sym ''&'' # tail" "take_mut tail = (m,sub)"
        "p = PRef m q" "read_pattern n tab sub = Some q"
    | (At) m x q lhs rhs left where "ts = lhs @ ty_sym ''@'' # rhs" "p = PAt m x q"
        "read_pattern n tab lhs = Some left" "read_pattern n tab rhs = Some q"
        "(m = Shared \<and> (\<exists>i. x = Raw i \<and> left = PRawIdent i)) \<or> left = PVar m x"
      by blast
    then show ?thesis
    proof cases
      case (Grouped body)
      note ts = Grouped(1) and body = Grouped(2)
      have source: "list_all (source_token_valid tab) body" using Suc.prems(2) unfolding ts
        by (simp add: source_token_valid_def list_all_iff)
      show ?thesis by (rule Suc.IH[OF body source Suc.prems(3)])
    next
      case (Variable m x i)
      show ?thesis using False unfolding Variable by simp
    next
      case (Reference m q tail sub)
      note ts = Reference(1) and mode = Reference(2) and p = Reference(3) and read = Reference(4)
      have tail: "list_all (source_token_valid tab) tail" using Suc.prems(2) unfolding ts by simp
      from reference_pattern_source[OF tail mode]
      have sub: "list_all (source_token_valid tab) sub"
        and word: "m = Mut \<Longrightarrow> source_token_valid tab (token_name ''mut'')" .
      have child: "source_binding_pattern q" using Suc.prems(3) unfolding p by simp
      obtain f where f: "binding_pattern_valid tab f" "binding_pattern_ast f = q"
         "printed_token_names_known tab (binding_pattern_tokens f)"
        using Suc.IH[OF read sub child] by blast
      show ?thesis using f word unfolding p
        by (intro exI[of _ "BindingReference m f"]; cases m; simp add: printed_token_names_known_def source_token_valid_def ty_sym_def)
    next
      case (At m x q lhs rhs left)
      note ts = At(1) and p = At(2) and lhs = At(3) and rhs = At(4) and core = At(5)
      have source: "list_all (source_token_valid tab) lhs" "list_all (source_token_valid tab) rhs"
        using Suc.prems(2) unfolding ts by (simp_all add: list_all_append)
      have child: "source_binding_pattern q" using Suc.prems(3) unfolding p by simp
      obtain f where f: "binding_pattern_valid tab f" "binding_pattern_ast f = q"
         "printed_token_names_known tab (binding_pattern_tokens f)"
         using Suc.IH[OF rhs source(2) child] by blast
      have supported: "source_parameter_head left" using core lhs
        by (auto dest: source_pattern_is_source_binding)
      obtain h where h: "parameter_head_valid tab h" "parameter_pattern h = left"
        "printed_token_names_known tab (parameter_head_tokens h)"
        using read_source_parameter_head[OF lhs source(1) supported] by blast
      obtain mode s i where h': "h = Named mode s i"
        using h(2) core by (cases h; auto)
      have eq: "mode = m" "x = Raw i" using h(2) core unfolding h'
        by (cases mode; auto)+
      have h': "h = Named m s i" using h' eq(1) by simp
      note x = eq(2)
      let ?form = "BindingAt m s i f"
      have valid: "binding_pattern_valid tab ?form" using f(1) h(1) unfolding h' by simp
      have ast: "binding_pattern_ast ?form = p" unfolding p x using f(2) by simp
      have known: "printed_token_names_known tab (binding_pattern_tokens ?form)"
        using h(3) f(3) unfolding h'
        by (simp add: printed_token_names_known_def list_all_append ty_sym_def)
      show "\<exists>f. binding_pattern_valid tab f \<and> binding_pattern_ast f = p \<and>
        printed_token_names_known tab (binding_pattern_tokens f)"
        using valid ast known by blast
    qed
  qed
qed

end

end
