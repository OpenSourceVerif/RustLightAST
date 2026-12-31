theory Roundtrip_Record_Pattern_Reader
  imports Roundtrip_Path_Pattern_Reader
begin

context begin

abbreviation read_record_pattern_field where
  "read_record_pattern_field tab parse tokens \<equiv> do {
     (i,more) \<leftarrow> take_name tab tokens;
     if more = [] then Some (i,PRawIdent i)
     else if ty_starts (ty_sym '':'') more then map_option (Pair i) (parse (tl more))
     else None
   }"

lemma read_printed_record_pattern_field:
  assumes name: "decl_name s" "symbol tab s = Some i"
    and read: "read_pattern n tab ts = Some p"
  shows "read_record_pattern_field tab (read_pattern n tab)
      (Atom NameTok s # ty_sym '':'' # ts) = Some (i,p)"
  using name read by (simp add: ty_sym_def)

lemma read_printed_record_pattern_fields:
  assumes field: "ty_map_options (read_record_pattern_field tab (read_pattern n tab))
        (if rest then butlast (ty_csv inside) else ty_csv inside) = Some fields"
    and marker: "rest = (ty_csv inside \<noteq> [] \<and> last (ty_csv inside) = [ty_sym ''..''])"
    and path: "read_path tab tokens = Some (ids,[Group Curly inside])"
    and no_at: "split_plain (ty_sym ''@'') tokens = (tokens,[])"
  shows "other_pattern_reader tab n (read_pattern n tab) tokens = Some (PStruct (source_path ids) fields rest)"
  unfolding other_pattern_reader_def no_at
  by (simp only: prod.case list.case path option.case lexeme.case delim.case Let_def marker[symmetric] field option.map)

lemma source_record_pattern_field:
  assumes read: "read_record_pattern_field tab (read_pattern n tab) ts = Some (i,p)"
    and valid: "list_all (source_token_valid tab) ts"
  obtains (shorthand) name where "printed_identifier name" "decl_name name" "symbol tab name = Some i"
         "p = PRawIdent i"
    | (explicit) name rhs where "printed_identifier name" "decl_name name" "symbol tab name = Some i"
         "read_pattern n tab rhs = Some p" "list_all (source_token_valid tab) rhs"
proof -
  obtain i' more where first: "take_name tab ts = Some (i',more)"
    using read by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
  obtain name where name: "ts = Atom NameTok name # more" "printed_identifier name"
    "symbol tab name = Some i'" "decl_name name"
    by (rule read_source_declared_name[OF first source_tokens_are_lexed[OF valid]])
  show thesis
  proof (cases more)
    case Nil
    have "i' = i" "p = PRawIdent i" using read first unfolding Nil by auto
    then show thesis using shorthand[OF name(2,4)] name(3) by simp
  next
    case (Cons t rhs)
    have "i' = i" and inner: "read_pattern n tab rhs = Some p"
      using read first unfolding Cons by (auto simp: map_option_eq_Some split: if_splits)
    moreover have "list_all (source_token_valid tab) rhs" using valid unfolding name(1) Cons by simp
    ultimately show thesis using explicit[OF name(2,4)] name(3) by simp
  qed
qed

private lemma other_record_pattern_origin:
  assumes read: "other_pattern_reader tab n (read_pattern n tab) tokens = Some (PStruct p fs rest)"
  obtains ids body where "p = source_path ids" "read_path tab tokens = Some (ids,[Group Curly body])"
    "rest = (ty_csv body \<noteq> [] \<and> last (ty_csv body) = [ty_sym ''..''])"
    "ty_map_options (read_record_pattern_field tab (read_pattern n tab))
       (if rest then butlast (ty_csv body) else ty_csv body) = Some fs"
proof -
  obtain lhs tail where split: "split_plain (ty_sym ''@'') tokens = (lhs,tail)"
    by (cases "split_plain (ty_sym ''@'') tokens")
  have tail: "tail = []"
  proof (cases tail)
    case (Cons marker after)
    obtain lhs_pat rhs_pat where
      pat: "(case lhs_pat of PRawIdent i \<Rightarrow> Some (PAt Shared (Raw i) rhs_pat)
        | PVar m x \<Rightarrow> Some (PAt m x rhs_pat) | _ \<Rightarrow> None) = Some (PStruct p fs rest)"
      using read unfolding other_pattern_reader_def split Cons by (auto simp: Option.bind_eq_Some_conv)
    from pat show ?thesis by (cases lhs_pat; simp)
  qed simp
  obtain ids suffix where path: "read_path tab tokens = Some (ids,suffix)"
    using read unfolding other_pattern_reader_def split tail by (cases "read_path tab tokens"; auto)
  have other: "(generic_args n tab more \<bind> (\<lambda>(ts,tail).
      if ts = [] \<or> \<not> ty_starts (ty_sym ''::'') tail then None
      else map_option (PAssocUnit (source_path ids) ts) (whole (take_name tab) (tl tail)))) \<noteq> Some (PStruct p fs rest)"
    for more by (auto simp: map_option_eq_Some Option.bind_eq_Some_conv split: if_splits prod.splits)
  note from_path = read[unfolded other_pattern_reader_def split tail, simplified path]
  have parts: "\<exists>body. p = source_path ids \<and> suffix = [Group Curly body] \<and>
        rest = (ty_csv body \<noteq> [] \<and> last (ty_csv body) = [ty_sym ''..'']) \<and>
        ty_map_options (read_record_pattern_field tab (read_pattern n tab))
          (if rest then butlast (ty_csv body) else ty_csv body) = Some fs"
  proof (cases suffix)
    case Nil
    then show ?thesis using from_path by simp
  next
    case (Cons t ts)
    show ?thesis
    proof (cases t)
      case (Atom k s)
      then show ?thesis using from_path by (simp add: Cons other)
    next
      case (Group d body)
      show ?thesis
      proof (cases ts)
        case (Cons x xs)
        then show ?thesis using from_path \<open>suffix = t # ts\<close> Group
          by (cases d; simp add: other)
      next
        case Nil
        show ?thesis
        proof (cases d)
          case Round
          then show ?thesis using from_path Cons Group Nil by (simp add: map_option_eq_Some)
        next
          case Square
          then show ?thesis using from_path Cons Group Nil by (simp add: other)
        next
          case Curly
          show ?thesis
            using from_path unfolding Cons Group Nil Curly
            by (intro exI[of _ body]; simp add: map_option_eq_Some Let_def)
        qed
      qed
    qed
  qed
  then obtain body where ast: "p = source_path ids" and tail: "suffix = [Group Curly body]"
    and marker: "rest = (ty_csv body \<noteq> [] \<and> last (ty_csv body) = [ty_sym ''..''])"
    and fields: "ty_map_options (read_record_pattern_field tab (read_pattern n tab))
          (if rest then butlast (ty_csv body) else ty_csv body) = Some fs" by blast
  show thesis by (rule that[OF ast path[unfolded tail] marker fields])
qed

lemma source_record_pattern_input:
  assumes read: "read_pattern (Suc n) tab tokens = Some (PStruct p fs rest)"
  obtains (grouped) inside where "tokens = [Group Round inside]"
       "read_pattern n tab inside = Some (PStruct p fs rest)"
    | (direct) ids body where "\<forall>s tail. tokens \<noteq> Atom PunctTok s # tail"
       "p = source_path ids" "read_path tab tokens = Some (ids,[Group Curly body])"
       "ty_map_options (read_record_pattern_field tab (read_pattern n tab))
           (if rest then butlast (ty_csv body) else ty_csv body) = Some fs"
proof -
  have no_range: "read_integer_range_pattern ts \<noteq> Some (PStruct p fs rest)" for ts
    unfolding read_integer_range_pattern_def Let_def
    by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some split: prod.splits list.splits if_splits)
  have no_literal: "map_option PLit (read_lit t) \<noteq> Some (PStruct p fs rest)" for t
    by (cases "read_lit t"; simp)
  from read have decoded: "(\<exists>inside. tokens = [Group Round inside] \<and> read_pattern n tab inside = Some (PStruct p fs rest))
      \<or> (other_pattern_reader tab n (read_pattern n tab) tokens = Some (PStruct p fs rest) \<and>
          (\<forall>s tail. tokens \<noteq> Atom PunctTok s # tail))"
    apply (subst (asm) read_pattern.simps(2))
    apply (fold other_pattern_reader_def)
    by (auto simp: no_range no_literal Let_def map_option_eq_Some comp_def ty_sym_def
         split: list.splits option.splits lexeme.splits lex_kind.splits delim.splits if_splits prod.splits
         del: read_pattern.simps)
  then show thesis
  proof (elim disjE)
    assume "\<exists>inside. tokens = [Group Round inside] \<and> read_pattern n tab inside = Some (PStruct p fs rest)"
    then obtain inside where tokens: "tokens = [Group Round inside]"
      and inner: "read_pattern n tab inside = Some (PStruct p fs rest)" by blast
    show thesis by (rule grouped[OF tokens inner])
  next
    assume parts: "other_pattern_reader tab n (read_pattern n tab) tokens = Some (PStruct p fs rest) \<and>
       (\<forall>s tail. tokens \<noteq> Atom PunctTok s # tail)"
    have other: "other_pattern_reader tab n (read_pattern n tab) tokens = Some (PStruct p fs rest)"
      and prefix: "\<forall>s tail. tokens \<noteq> Atom PunctTok s # tail" using parts by blast+
    from other_record_pattern_origin[OF other] obtain ids body where ast: "p = source_path ids"
      and path: "read_path tab tokens = Some (ids,[Group Curly body])"
      and fields: "ty_map_options (read_record_pattern_field tab (read_pattern n tab))
          (if rest then butlast (ty_csv body) else ty_csv body) = Some fs" by blast
    show thesis by (rule direct[OF prefix ast path fields])
  qed
qed

end

end
