theory Roundtrip_Path_Pattern_Reader
  imports Roundtrip_Wrapped_Patterns
begin

context begin

lemma split_plain_without_marker:
  assumes "ty_sym marker \<notin> set ts"
  shows "split_plain (ty_sym marker) ts = (ts,[])"
  using assms
proof (induction ts)
  case Nil
  then show ?case by simp
next
  case (Cons t ts)
  have "ty_same_atom (ty_sym marker) t = False"
    using Cons.prems by (cases t; simp add: ty_sym_def)
  with Cons show ?case by simp
qed

lemma written_path_has_no_marker:
  assumes "marker \<noteq> ''::''"
  shows "ty_sym marker \<notin> set (written_path_tokens ns)"
  by (induction ns; simp add: assms ty_sym_def)

private lemma path_pattern_not_range:
  assumes "ty_sym ''..'' \<notin> set ts" "ty_sym ''..='' \<notin> set ts"
  shows "read_integer_range_pattern ts = None"
  unfolding read_integer_range_pattern_def
  by (simp add: Let_def split_plain_without_marker[OF assms(1)] split_plain_without_marker[OF assms(2)])

private lemma single_pattern_alternative:
  assumes "ty_sym ''|'' \<notin> set ts" "ts \<noteq> []"
  shows "split_delimited (ty_sym ''|'') ts = [ts]"
  using assms
proof (induction ts)
  case Nil
  then show ?case by simp
next
  case (Cons t ts)
  have "ty_same_atom (ty_sym ''|'') t = False" using Cons.prems by (cases t; simp add: ty_sym_def)
  with Cons show ?case by (cases ts; simp add: Let_def)
qed

lemma written_pattern_uses_path_reader:
  assumes names: "ns \<noteq> []"
    and shape: "extra = [] \<and> 1 < length ns \<or> (\<exists>d body. extra = [Group d body])"
    and read: "other_pattern_reader tab n (read_pattern n tab) (written_path_tokens ns @ extra) = Some p"
  shows "read_pattern (Suc n) tab (written_path_tokens ns @ extra) = Some p"
proof -
  obtain head tail where path: "ns = head # tail" using names by (cases ns; auto)
  let ?input = "written_path_tokens ns @ extra"
  have absent: "ty_sym marker \<notin> set ?input" if "marker \<noteq> ''::''" for marker
    using written_path_has_no_marker[OF that, of ns] shape by (auto simp: ty_sym_def)
  have no_bar: "split_delimited (ty_sym ''|'') ?input = [?input]"
    by (rule single_pattern_alternative[OF absent]; simp add: path)
  have no_range: "read_integer_range_pattern ?input = None"
    by (rule path_pattern_not_range; rule absent; simp)
  have shape: "(\<exists>x d body. ?input = [Atom NameTok x,Group d body]) \<or>
     (\<exists>x a b ts. ?input = Atom NameTok x # a # b # ts)"
  proof (cases tail)
    case Nil
    then show ?thesis using shape by (auto simp: path)
  next
    case (Cons h t)
    then show ?thesis by (simp add: path)
  qed
  show ?thesis using shape read
    apply (subst read_pattern.simps(2))
    apply (fold other_pattern_reader_def)
    apply (simp only: Let_def no_bar no_range list.size numeral_1_eq_Suc_0 not_less_eq_eq less_irrefl add_0_right option.case if_False)
    by (auto del: read_pattern.simps split: lexeme.splits lex_kind.splits)
qed

lemma read_canonical_unit_constructor_pattern:
  assumes names: "written_path_names tab ns" and count: "1 < length ns"
  shows "read_pattern (Suc n) tab (written_path_tokens ns) = Some (PCtor (source_path (map snd ns)) None)"
proof -
  have ns: "ns \<noteq> []" using count by auto
  have path: "read_path tab (written_path_tokens ns) = Some (map snd ns,[])"
    using read_relative_written_path[OF names ns, of "[]"] by simp
  have sep: "ty_sym ''@'' \<notin> set (written_path_tokens ns)"
    by (rule written_path_has_no_marker; simp)
  have read: "other_pattern_reader tab n (read_pattern n tab) (written_path_tokens ns) =
        Some (PCtor (source_path (map snd ns)) None)"
    unfolding other_pattern_reader_def split_plain_without_marker[OF sep] by (simp add: path)
  have shape: "[] = ([] :: lexeme list) \<and> 1 < length ns \<or> (\<exists>d body. [] = [Group d body])"
    using count by simp
  show ?thesis using written_pattern_uses_path_reader[OF ns shape] read by simp
qed

lemma read_canonical_tuple_constructor_pattern:
  assumes names: "written_path_names tab ns" and ns: "ns \<noteq> []"
    and args: "ty_map_options (read_pattern n tab) (ty_csv inside) = Some ps"
  shows "read_pattern (Suc n) tab (written_path_tokens ns @ [Group Round inside]) =
     Some (PCtor (source_path (map snd ns)) (Some ps))"
proof -
  let ?input = "written_path_tokens ns @ [Group Round inside]"
  have path: "read_path tab ?input = Some (map snd ns,[Group Round inside])"
    by (rule read_relative_written_path[OF names ns]; simp)
  have sep: "ty_sym ''@'' \<notin> set ?input"
    using written_path_has_no_marker[of "''@''" ns] by (simp add: ty_sym_def)
  have read: "other_pattern_reader tab n (read_pattern n tab) ?input =
        Some (PCtor (source_path (map snd ns)) (Some ps))"
    unfolding other_pattern_reader_def split_plain_without_marker[OF sep] by (simp add: path args)
  show ?thesis by (rule written_pattern_uses_path_reader[OF ns _ read]; blast)
qed

private lemma other_constructor_pattern_parts:
  assumes read: "other_pattern_reader tab n (read_pattern n tab) tokens = Some (PCtor p args)"
  obtains ids suffix where "p = source_path ids" "read_path tab tokens = Some (ids,suffix)"
    "case args of None \<Rightarrow> suffix = []
      | Some ps \<Rightarrow> (\<exists>inside. suffix = [Group Round inside] \<and>
          ty_map_options (read_pattern n tab) (ty_csv inside) = Some ps)"
proof -
  obtain lhs tail where split: "split_plain (ty_sym ''@'') tokens = (lhs,tail)"
    by (cases "split_plain (ty_sym ''@'') tokens")
  have tail: "tail = []"
  proof (cases tail)
    case (Cons marker after)
    obtain lhs_pat rhs_pat where
      pat: "(case lhs_pat of PRawIdent i \<Rightarrow> Some (PAt Shared (Raw i) rhs_pat)
        | PVar m x \<Rightarrow> Some (PAt m x rhs_pat) | _ \<Rightarrow> None) = Some (PCtor p args)"
      using read unfolding other_pattern_reader_def split Cons
      by (auto simp: Option.bind_eq_Some_conv)
    from pat show ?thesis by (cases lhs_pat; simp)
  qed simp
  obtain ids suffix where path: "read_path tab tokens = Some (ids,suffix)"
    using read unfolding other_pattern_reader_def split tail by (cases "read_path tab tokens"; auto)
  have other: "(generic_args n tab more \<bind> (\<lambda>(ts,tail).
      if ts = [] \<or> \<not> ty_starts (ty_sym ''::'') tail then None
      else map_option (PAssocUnit (source_path ids) ts) (whole (take_name tab) (tl tail)))) \<noteq> Some (PCtor p args)"
    for more
    by (auto simp: map_option_eq_Some Option.bind_eq_Some_conv split: if_splits prod.splits)
  note from_path = read[unfolded other_pattern_reader_def split tail, simplified path]
  have ctor: "p = source_path ids \<and> (case args of None \<Rightarrow> suffix = []
        | Some ps \<Rightarrow> (\<exists>inside. suffix = [Group Round inside] \<and>
             ty_map_options (read_pattern n tab) (ty_csv inside) = Some ps))"
    using from_path
    by (cases suffix; auto simp: other map_option_eq_Some comp_def Let_def split: lexeme.splits delim.splits list.splits)
  have ast: "p = source_path ids" and form: "case args of None \<Rightarrow> suffix = []
      | Some ps \<Rightarrow> (\<exists>inside. suffix = [Group Round inside] \<and>
          ty_map_options (read_pattern n tab) (ty_csv inside) = Some ps)"
    using ctor by blast+
  show ?thesis by (rule that[OF ast path form])
qed

lemma read_constructor_pattern_input:
  assumes read: "read_pattern (Suc n) tab tokens = Some (PCtor p args)"
  obtains (grouped) inside where "tokens = [Group Round inside]"
       "read_pattern n tab inside = Some (PCtor p args)"
    | (direct) ids suffix where "\<exists>s ts. tokens = Atom NameTok s # ts \<and> ts \<noteq> []"
       "p = source_path ids" "read_path tab tokens = Some (ids,suffix)"
       "case args of None \<Rightarrow> suffix = []
         | Some ps \<Rightarrow> (\<exists>inside. suffix = [Group Round inside] \<and>
              ty_map_options (read_pattern n tab) (ty_csv inside) = Some ps)"
proof -
  have no_range: "read_integer_range_pattern ts \<noteq> Some (PCtor p args)" for ts
    unfolding read_integer_range_pattern_def Let_def
    by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some split: prod.splits list.splits if_splits)
  have no_literal: "map_option PLit (read_lit t) \<noteq> Some (PCtor p args)" for t
    by (cases "read_lit t"; simp)
  from read have decoded: "(\<exists>inside. tokens = [Group Round inside] \<and> read_pattern n tab inside = Some (PCtor p args))
      \<or> (other_pattern_reader tab n (read_pattern n tab) tokens = Some (PCtor p args) \<and>
          (\<forall>s. tokens \<noteq> [Atom NameTok s]) \<and> (\<forall>s tail. tokens \<noteq> Atom PunctTok s # tail))"
    apply (subst (asm) read_pattern.simps(2))
    apply (fold other_pattern_reader_def)
    by (auto simp: no_range no_literal Let_def map_option_eq_Some comp_def ty_sym_def
         split: list.splits option.splits lexeme.splits lex_kind.splits delim.splits if_splits prod.splits
         del: read_pattern.simps)
  then show thesis
  proof (elim disjE)
    assume "\<exists>inside. tokens = [Group Round inside] \<and> read_pattern n tab inside = Some (PCtor p args)"
    then obtain inside where tokens: "tokens = [Group Round inside]"
      and inner: "read_pattern n tab inside = Some (PCtor p args)" by blast
    show thesis by (rule grouped[OF tokens inner])
  next
    assume parts: "other_pattern_reader tab n (read_pattern n tab) tokens = Some (PCtor p args) \<and>
       (\<forall>s. tokens \<noteq> [Atom NameTok s]) \<and> (\<forall>s tail. tokens \<noteq> Atom PunctTok s # tail)"
    have other: "other_pattern_reader tab n (read_pattern n tab) tokens = Some (PCtor p args)"
      using parts by blast
    from other_constructor_pattern_parts[OF other] obtain ids suffix where ast: "p = source_path ids"
      and path: "read_path tab tokens = Some (ids,suffix)"
      and args: "case args of None \<Rightarrow> suffix = []
         | Some ps \<Rightarrow> (\<exists>inside. suffix = [Group Round inside] \<and>
              ty_map_options (read_pattern n tab) (ty_csv inside) = Some ps)" .
    have first: "\<exists>s ts. tokens = Atom NameTok s # ts \<and> ts \<noteq> []"
    proof (cases tokens)
      case Nil
      then show ?thesis using path by simp
    next
      case (Cons head more)
      show ?thesis
      proof (cases head)
        case (Group delim inside)
        then show ?thesis using path unfolding Cons by simp
      next
        case (Atom k word)
        show ?thesis using path parts unfolding Cons Atom by (cases k; auto)
      qed
    qed
    show thesis by (rule direct[OF first ast path args])
  qed
qed

end

end
