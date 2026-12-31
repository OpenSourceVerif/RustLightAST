theory Roundtrip_Type_Normalization
  imports Roundtrip_Type_Angles Roundtrip_Type_Forms
begin

context begin

private fun type_first_name where
  "type_first_name (Atom NameTok s # ts) = Some (s,ts)"
| "type_first_name _ = None"

private definition type_path_continue where
  "type_path_continue ts = (after_token (ty_sym ''::'') ts \<bind> type_first_name)"

lemma type_expansion_keeps_nonangle_separator:
  assumes "sep \<noteq> ''<''" "sep \<noteq> ''>''" "sep \<noteq> ''<<''" "sep \<noteq> ''>>''"
  shows "after_token (ty_sym sep) (expand_type_tokens ts) =
      map_option expand_type_tokens (after_token (ty_sym sep) ts)"
proof (cases ts)
  case Nil
  then show ?thesis by (simp add: after_token_def)
next
  case (Cons t tail)
  show ?thesis
  proof (cases t)
    case (Atom kind word)
    show ?thesis unfolding Cons Atom
      using assms by (cases kind; auto simp: ty_sym_def after_token_def split: if_splits)
  qed (simp add: Cons after_token_def ty_sym_def split: option.splits)
qed

private lemma type_first_name_expand:
  "type_first_name (expand_type_tokens ts) = map_option (map_prod id expand_type_tokens) (type_first_name ts)"
proof (cases ts)
  case Nil
  then show ?thesis by simp
next
  case (Cons t tail)
  show ?thesis
  proof (cases t)
    case (Atom k s)
    show ?thesis unfolding Cons Atom by (cases k; simp add: ty_sym_def split: if_splits)
  qed (simp add: Cons)
qed

private lemma type_path_continue_expand:
  "type_path_continue (expand_type_tokens ts) = map_option (map_prod id expand_type_tokens) (type_path_continue ts)"
proof -
  have "after_token (ty_sym ''::'') (expand_type_tokens ts) = map_option expand_type_tokens (after_token (ty_sym ''::'') ts)"
    by (rule type_expansion_keeps_nonangle_separator; simp)
  then show ?thesis unfolding type_path_continue_def
    by (cases "after_token (ty_sym ''::'') ts"; simp add: type_first_name_expand)
qed

private lemma type_path_continue_position:
  assumes "type_path_continue ts = Some (name,rest)"
  shows "ts = ty_sym ''::'' # Atom NameTok name # rest"
proof -
  have exact: "ty_same_atom (ty_sym ''::'') t \<Longrightarrow> t = ty_sym ''::''" for t
    by (cases t; simp add: ty_sym_def)
  obtain tail where take: "after_token (ty_sym ''::'') ts = Some tail"
    and name: "type_first_name tail = Some (name,rest)"
    using assms unfolding type_path_continue_def by (auto simp: Option.bind_eq_Some_conv)
  have head: "ts = ty_sym ''::'' # tail"
    using take by (cases ts; auto simp: after_token_def split: if_splits dest: exact)
  obtain t more where tail: "tail = t # more" using name by (cases tail; auto)
  have tail': "tail = Atom NameTok name # rest"
  proof (cases t)
    case (Atom k word)
    show ?thesis using name unfolding tail Atom by (cases k; auto)
  next
    case (Group d body)
    show ?thesis using name unfolding tail Group by simp
  qed
  show ?thesis unfolding head tail' ..

qed

private lemma path_segments_with_continuation:
  "path_segments tab (Atom NameTok name # rest) =
   (if ty_ident name then symbol tab name \<bind> (\<lambda>i.
      case type_path_continue rest of
        Some (next_name,tail) \<Rightarrow> map_option (apfst ((#) i)) (path_segments tab (Atom NameTok next_name # tail))
      | None \<Rightarrow> Some ([i],rest))
    else None)"
proof (cases rest)
  case Nil
  show ?thesis unfolding Nil
    by (cases "symbol tab name"; simp add: type_path_continue_def after_token_def ty_sym_def)
next
  case (Cons t tail)
  note outer = Cons
  show ?thesis
  proof (cases t)
    case (Atom kind word)
    note atom = Atom
    show ?thesis
    proof (cases kind)
      case PunctTok
      note punctuation = PunctTok
      show ?thesis
      proof (cases tail)
        case Nil
        show ?thesis unfolding outer atom punctuation Nil
          by (cases "symbol tab name"; simp add: type_path_continue_def after_token_def ty_sym_def)
      next
        case (Cons u more)
        note nonempty = Cons
        show ?thesis
        proof (cases u)
          case (Atom k s)
          show ?thesis unfolding outer atom punctuation nonempty Atom
            by (cases k; simp add: type_path_continue_def after_token_def ty_sym_def apfst_def map_conv_bind_option comp_def map_prod_def case_prod_unfold
                split: option.splits prod.splits)
        next
          case (Group d body)
          show ?thesis unfolding outer atom punctuation nonempty Group
            by (cases "symbol tab name"; simp add: type_path_continue_def after_token_def ty_sym_def)
        qed
      qed
    qed (simp_all add: outer atom type_path_continue_def after_token_def ty_sym_def map_conv_bind_option comp_def split: option.splits)
  qed (simp add: outer type_path_continue_def after_token_def ty_sym_def map_conv_bind_option comp_def split: option.splits)
qed

private lemma path_segments_expands:
  "path_segments tab (expand_type_tokens ts) = map_option (map_prod id expand_type_tokens) (path_segments tab ts)"
proof (induction ts rule: length_induct)
  case (1 ts)
  show ?case
  proof (cases ts)
    case Nil
    then show ?thesis by simp
  next
    case (Cons t rest)
    show ?thesis
    proof (cases t)
      case (Atom k s)
      show ?thesis
      proof (cases k)
        case NameTok
        have tokens: "ts = Atom NameTok s # rest" unfolding Cons Atom NameTok ..
        have exp: "expand_type_tokens (Atom NameTok s # rest) = Atom NameTok s # expand_type_tokens rest" by simp
        show ?thesis
        proof (cases "type_path_continue rest")
          case None
          have normalized: "type_path_continue (expand_type_tokens rest) = None"
            using type_path_continue_expand[of rest] unfolding None by simp
          show ?thesis unfolding tokens exp
            apply (subst path_segments_with_continuation[of tab s "expand_type_tokens rest"])
            apply (subst path_segments_with_continuation[of tab s rest])
            using normalized None by (cases "symbol tab s"; simp)
        next
          case (Some part)
          obtain next_name tail where part: "part = (next_name,tail)" by (cases part)
          have cont: "type_path_continue rest = Some (next_name,tail)" unfolding Some part ..
          have more: "type_path_continue (expand_type_tokens rest) = Some (next_name,expand_type_tokens tail)"
            using type_path_continue_expand[of rest] unfolding cont by simp
          have rest: "rest = ty_sym ''::'' # Atom NameTok next_name # tail"
            by (rule type_path_continue_position[OF cont])
          have smaller: "length (Atom NameTok next_name # tail) < length ts" unfolding tokens rest by simp
          have recursive: "path_segments tab (Atom NameTok next_name # expand_type_tokens tail) =
              map_option (map_prod id expand_type_tokens) (path_segments tab (Atom NameTok next_name # tail))"
            using "1.IH"[rule_format, OF smaller] by simp
          show ?thesis unfolding tokens exp
            apply (subst path_segments_with_continuation[of tab s "expand_type_tokens rest"])
            apply (subst path_segments_with_continuation[of tab s rest])
            using recursive cont more
            by (cases "symbol tab s"; simp add: apfst_def map_option_case split: option.splits prod.splits)
        qed
      next
        case PunctTok
        show ?thesis unfolding Cons Atom PunctTok
          by (simp add: ty_sym_def split: if_splits)
      qed (simp_all add: Cons Atom)
    qed (simp add: Cons)
  qed
qed

lemma read_path_expands:
  "read_path tab (expand_type_tokens ts) = map_option (map_prod id expand_type_tokens) (read_path tab ts)"
proof (cases ts)
  case Nil
  then show ?thesis by simp
next
  case (Cons t rest)
  show ?thesis
  proof (cases t)
    case (Atom k s)
    show ?thesis
    proof (cases k)
      case NameTok
      show ?thesis unfolding Cons Atom NameTok
        using path_segments_expands[of tab "Atom NameTok s # rest"] by simp
    next
      case PunctTok
      show ?thesis unfolding Cons Atom PunctTok
        using path_segments_expands[of tab rest]
        by (cases "symbol tab []"; cases "path_segments tab rest";
            simp add: ty_sym_def split: if_splits prod.splits)
    qed (simp_all add: Cons Atom)
  qed (simp add: Cons)
qed

private definition type_reader_expands where
  "type_reader_expands reader =
    (\<forall>ts. reader (expand_type_tokens ts) =
      map_option (map_prod id expand_type_tokens) (reader ts))"

private lemma whole_expanded_type:
  "type_reader_expands reader \<Longrightarrow> whole reader (expand_type_tokens ts) = whole reader ts"
  unfolding type_reader_expands_def
proof -
  assume readers: "\<forall>ts. reader (expand_type_tokens ts) =
      map_option (map_prod id expand_type_tokens) (reader ts)"
  have normalized: "reader (expand_type_tokens ts) =
      map_option (map_prod id expand_type_tokens) (reader ts)" using readers by simp
  show ?thesis
  proof (cases "reader ts")
    case None
    show ?thesis unfolding whole_def normalized None by simp
  next
    case (Some result)
    obtain child rest where pair: "result = (child,rest)" by (cases result)
    show ?thesis unfolding whole_def normalized Some pair
      by (cases rest; cases "expand_type_tokens rest"; auto)
  qed
qed

private lemma mapped_expanded_types:
  "type_reader_expands reader \<Longrightarrow>
    ty_map_options (whole reader) (map expand_type_tokens chunks) = ty_map_options (whole reader) chunks"
  by (induction chunks; simp add: whole_expanded_type split: option.splits)

private lemma names_with_args_reader_expands:
  assumes ready: "type_reader_expands reader"
  shows "type_reader_expands (\<lambda>tokens. read_path tab tokens \<bind> (\<lambda>(path,more).
       case ty_open_angles more of
         None \<Rightarrow> Some (path_type tab path [],more)
       | Some (args, rest) \<Rightarrow> map_option (\<lambda>tys. (path_type tab path tys,rest))
            (ty_map_options (whole reader) (ty_csv args))))"
  unfolding type_reader_expands_def
proof (intro allI)
  fix tokens
  show "((read_path tab (expand_type_tokens tokens) \<bind> (\<lambda>(path,more).
       case ty_open_angles more of
         None \<Rightarrow> Some (path_type tab path [],more)
       | Some (args, rest) \<Rightarrow> map_option (\<lambda>tys. (path_type tab path tys,rest))
            (ty_map_options (whole reader) (ty_csv args))))) =
    map_option (map_prod id expand_type_tokens)
      (read_path tab tokens \<bind> (\<lambda>(path,more).
       case ty_open_angles more of
         None \<Rightarrow> Some (path_type tab path [],more)
       | Some (args, rest) \<Rightarrow> map_option (\<lambda>tys. (path_type tab path tys,rest))
            (ty_map_options (whole reader) (ty_csv args))))"
  proof (cases "read_path tab tokens")
    case None
    then show ?thesis by (simp add: read_path_expands)
  next
    case (Some result)
    obtain path more where pair: "result = (path,more)" by (cases result)
    note path = Some
    show ?thesis
    proof (cases "ty_open_angles more")
      case None
      then show ?thesis unfolding read_path_expands path pair by (simp add: angle_open_expands_types)
    next
      case (Some args_result)
      obtain args rest where args_pair: "args_result = (args,rest)" by (cases args_result)
      show ?thesis unfolding read_path_expands path pair angle_open_expands_types Some args_pair
        by (simp add: angle_open_expands_types type_csv_expands mapped_expanded_types[OF ready]
            option.map_comp comp_def split: option.splits)
    qed
  qed
qed

private definition reference_head_reader where
  "reference_head_reader tab ts =
    (let (l, tail) = (case ts of [] \<Rightarrow> (None, [])
       | t # more \<Rightarrow> (case read_lifetime tab t of None \<Rightarrow> (None, ts)
                  | Some lt \<Rightarrow> (Some lt, more)));
        (m, after) = take_mut tail
     in (l,m,after))"

private lemma take_mut_expands_type:
  "take_mut (expand_type_tokens ts) = map_prod id expand_type_tokens (take_mut ts)"
proof (cases ts)
  case Nil
  then show ?thesis by simp
next
  case (Cons t tail)
  show ?thesis
  proof (cases t)
    case (Atom k s)
    show ?thesis unfolding Cons Atom by (cases k; simp add: ty_sym_def split: if_splits)
  qed (simp add: Cons)
qed

lemma reference_head_expands_type:
  "reference_head_reader tab (expand_type_tokens ts) =
    map_prod id (map_prod id expand_type_tokens) (reference_head_reader tab ts)"
proof (cases ts)
  case Nil
  then show ?thesis by (simp add: reference_head_reader_def)
next
  case (Cons t tail)
  show ?thesis
  proof (cases t)
    case (Atom k s)
    show ?thesis
    proof (cases k)
      case PunctTok
      show ?thesis unfolding Cons Atom PunctTok
        by (cases "s = ''<<''"; cases "s = ''>>''";
            simp add: read_lifetime.simps ty_sym_def reference_head_reader_def Let_def)
    qed (simp_all add: Cons Atom reference_head_reader_def Let_def take_mut_expands_type split: option.splits prod.splits)
  qed (simp add: Cons reference_head_reader_def read_lifetime.simps Let_def)
qed

private lemma type_build_preserves_expanded_rest:
  "map_option (\<lambda>(t,r). (build t,r)) (map_option (map_prod id expand_type_tokens) result) =
    map_option (map_prod id expand_type_tokens) (map_option (\<lambda>(t,r). (build t,r)) result)"
  by (cases result; simp split: prod.splits)

private lemma expanded_reference_prefix:
  assumes ready: "type_reader_expands reader"
  shows "type_reader_expands (\<lambda>ts.
     case reference_head_reader tab ts of (l,m,after) \<Rightarrow>
       map_option (\<lambda>(t,r). (TyRef l m t,r)) (reader after))"
  using ready unfolding type_reader_expands_def
  by (auto simp: reference_head_expands_type type_build_preserves_expanded_rest
       split: prod.splits option.splits)

private lemma expanded_dyn_return:
  assumes ready: "type_reader_expands reader"
  shows "(if ty_starts (ty_sym ''->'') (expand_type_tokens ts) then
        map_option (\<lambda>(t,rest). (TyDynFn args t,rest)) (reader (tl (expand_type_tokens ts)))
      else Some (TyDynFn args TyUnit,expand_type_tokens ts)) =
    map_option (map_prod id expand_type_tokens)
      (if ty_starts (ty_sym ''->'') ts then
        map_option (\<lambda>(t,rest). (TyDynFn args t,rest)) (reader (tl ts))
      else Some (TyDynFn args TyUnit,ts))"
proof -
  have keep: "after_token (ty_sym ''->'') (expand_type_tokens ts) =
      map_option expand_type_tokens (after_token (ty_sym ''->'') ts)"
    by (rule type_expansion_keeps_nonangle_separator; simp)
  show ?thesis using keep ready
    unfolding after_token_def type_reader_expands_def
    by (auto simp: type_build_preserves_expanded_rest split: if_splits option.splits prod.splits)
qed

private definition dynamic_tail_reader where
  "dynamic_tail_reader reader ts =
    (case ts of Atom NameTok f # Group Round args # more \<Rightarrow>
       if f = ''Fn'' then ty_map_options (whole reader) (ty_csv args) \<bind> (\<lambda>params.
         if ty_starts (ty_sym ''->'') more then
           map_option (\<lambda>(t,r). (TyDynFn params t,r)) (reader (tl more))
         else Some (TyDynFn params TyUnit,more))
       else None | _ \<Rightarrow> None)"

private lemma dynamic_tail_reader_expands:
  assumes ready: "type_reader_expands reader"
  shows "dynamic_tail_reader reader (expand_type_tokens ts) =
     map_option (map_prod id expand_type_tokens) (dynamic_tail_reader reader ts)"
proof (cases ts)
  case Nil
  then show ?thesis by (simp add: dynamic_tail_reader_def)
next
  case (Cons head rest)
  show ?thesis
  proof (cases head)
    case (Atom kind word)
    show ?thesis
    proof (cases kind)
      case NameTok
      show ?thesis
      proof (cases rest)
        case Nil
        show ?thesis unfolding \<open>ts = head # rest\<close> Atom NameTok Nil
          by (simp add: dynamic_tail_reader_def)
      next
        case (Cons t more)
        have shape: "ts = Atom NameTok word # t # more"
          unfolding \<open>ts = head # rest\<close> Atom NameTok Cons ..
        show ?thesis
        proof (cases t)
          case (Group d body)
          show ?thesis unfolding shape Group
            by (cases d; simp add: dynamic_tail_reader_def expand_type_tokens_def[symmetric] type_csv_expands
                 mapped_expanded_types[OF ready] expanded_dyn_return[OF ready]
                 map_option_bind comp_def split: option.splits)
        next
          case (Atom k s)
          show ?thesis unfolding shape Atom
            by (cases k; simp add: dynamic_tail_reader_def ty_sym_def split: if_splits)
        qed
      qed
    qed (simp_all add: Cons Atom dynamic_tail_reader_def ty_sym_def split: if_splits)
  qed (simp add: Cons dynamic_tail_reader_def)
qed

private lemma literal_list_expands_type [simp]:
  "expand_type_tokens ts = [Atom LiteralTok word] \<longleftrightarrow> ts = [Atom LiteralTok word]"
proof (cases ts)
  case Nil
  then show ?thesis by simp
next
  case (Cons t tail)
  show ?thesis
  proof (cases t)
    case (Atom k s)
    show ?thesis unfolding Cons Atom by (cases k; simp add: ty_sym_def split: if_splits)
  qed (simp add: Cons)
qed

private definition slice_array_type_reader where
  "slice_array_type_reader reader args rest =
    (case ty_parts (ty_sym '';'') args of
       [a] \<Rightarrow> map_option (\<lambda>t. (TySlice t,rest)) (whole reader a)
     | [a,[Atom LiteralTok n]] \<Rightarrow> whole reader a \<bind> (\<lambda>t.
           decode_integer n \<bind> (\<lambda>(v,suffix).
             if suffix = None then Some (TyArray t (nat v),rest) else None))
     | _ \<Rightarrow> None)"

private lemma map_array_length_rest:
  "map_option (map_prod id expand_type_tokens)
    (case vn of (v, sf) \<Rightarrow> if sf = None then Some (TyArray t (nat v),rest) else None) =
   (case vn of (v, sf) \<Rightarrow> if sf = None then Some (TyArray t (nat v),expand_type_tokens rest) else None)"
  by (cases vn; simp)

private lemma slice_array_type_expands:
  assumes ready: "type_reader_expands reader"
  shows "slice_array_type_reader reader (expand_type_tokens args) (expand_type_tokens rest) =
      map_option (map_prod id expand_type_tokens) (slice_array_type_reader reader args rest)"
proof -
  have parts: "ty_parts (ty_sym '';'') (expand_type_tokens args) =
      map expand_type_tokens (ty_parts (ty_sym '';'') args)"
    by (rule type_parts_expand; simp add: ty_sym_def)
  have shape: "(case expand_type_tokens tokens of [Atom LiteralTok n] \<Rightarrow> f n | _ \<Rightarrow> None) =
      (case tokens of [Atom LiteralTok n] \<Rightarrow> f n | _ \<Rightarrow> None)" for tokens f
  proof (cases tokens)
    case Nil
    then show ?thesis by simp
  next
    case (Cons t ts)
    show ?thesis
    proof (cases t)
      case (Atom kind word)
      have observed: "(case expand_type_tokens ts of [] \<Rightarrow> f word | _ \<Rightarrow> None) =
          (case ts of [] \<Rightarrow> f word | _ \<Rightarrow> None)"
        by (cases "expand_type_tokens ts"; cases ts; auto)
      show ?thesis unfolding Cons Atom
        by (cases kind; simp add: ty_sym_def observed split: if_splits)
    qed (simp add: Cons)
  qed
  show ?thesis unfolding slice_array_type_reader_def parts
    by (cases "ty_parts (ty_sym '';'') args";
         simp add: whole_expanded_type[OF ready] shape map_option_bind option.map_comp comp_def map_array_length_rest split: list.splits option.splits prod.splits lexeme.splits lex_kind.splits if_splits)
qed

lemma read_type_expands_angles:
  "read_type fuel tab (expand_type_tokens ts) =
     map_option (map_prod id expand_type_tokens) (read_type fuel tab ts)"
proof (induction fuel arbitrary: ts)
  case 0
  then show ?case by simp
next
  case (Suc fuel)
  let ?reader = "read_type fuel tab"
  let ?path = "\<lambda>tokens. read_path tab tokens \<bind> (\<lambda>(path,more).
       case ty_open_angles more of None \<Rightarrow> Some (path_type tab path [],more)
       | Some (args, rest) \<Rightarrow> map_option (\<lambda>tys. (path_type tab path tys,rest))
            (ty_map_options (whole ?reader) (ty_csv args)))"
  let ?ref = "\<lambda>ts. case reference_head_reader tab ts of (l,m,after) \<Rightarrow>
    map_option (\<lambda>(t,r). (TyRef l m t,r)) (?reader after)"
  have reader: "type_reader_expands ?reader"
    unfolding type_reader_expands_def using Suc.IH by blast
  have path: "type_reader_expands ?path" by (rule names_with_args_reader_expands[OF reader])
  have refs: "type_reader_expands ?ref" by (rule expanded_reference_prefix[OF reader])
  have bypass: "read_type (Suc fuel) tab (ty_sym ''&'' # rest) = ?ref rest" for rest
    by (subst read_type.simps(2); simp add: ty_sym_def reference_head_reader_def Let_def
        split: prod.splits option.splits list.splits del: read_type.simps)
  have shared: "read_type (Suc fuel) tab (ty_sym ''&&'' # rest) =
       map_option (apfst (TyRef None Shared)) (?reader (ty_sym ''&'' # rest))" for rest
    by (subst read_type.simps(2); simp add: ty_sym_def del: read_type.simps)
  have path_named: "read_type (Suc fuel) tab (Atom NameTok name # rest) = ?path (Atom NameTok name # rest)"
    if "name \<noteq> ''_''" "name \<noteq> ''dyn''" for name rest using that
    by (subst read_type.simps(2); simp only: list.case lexeme.case lex_kind.case if_False)
  have path_abs: "read_type (Suc fuel) tab (ty_sym ''::'' # rest) = ?path (ty_sym ''::'' # rest)" for rest
    by (subst read_type.simps(2); simp add: ty_sym_def del: read_type.simps)
  have dyn: "read_type (Suc fuel) tab (token_name ''dyn'' # rest) = dynamic_tail_reader ?reader rest" for rest
    by (subst read_type.simps(2); simp add: token_name_def dynamic_tail_reader_def del: read_type.simps)
  show ?case
  proof (cases ts)
    case Nil
    then show ?thesis by simp
  next
    case (Cons head tail)
    show ?thesis
    proof (cases head)
      case (Atom k s)
      show ?thesis
      proof (cases k)
        case NameTok
        have tokens: "ts = Atom NameTok s # tail" unfolding Cons Atom NameTok ..
        show ?thesis
        proof (cases "s = ''dyn''")
          case True
          show ?thesis unfolding tokens True
            using dynamic_tail_reader_expands[OF reader, of tail]
            by (simp add: dyn[unfolded token_name_def] id_def del: read_type.simps)
        next
          case False
          note plain = False
          show ?thesis
          proof (cases "s = ''_''")
            case True
            show ?thesis unfolding tokens True by simp
          next
            case False
            have name: "type_reader_expands ?path" by (rule path)
            show ?thesis unfolding tokens using name[unfolded type_reader_expands_def, rule_format,
                of "Atom NameTok s # tail"]
              by (simp add: path_named[OF False plain] id_def del: read_type.simps)
          qed
        qed
      next
        case PunctTok
        have tokens: "ts = Atom PunctTok s # tail" unfolding Cons Atom PunctTok ..
        consider
          (SingleRef) "s = ''&''" | (DoubleRef) "s = ''&&''"
        | (Absolute) "s = ''::''" | (Never) "s = ''!''"
        | (Other) "s \<noteq> ''&''" "s \<noteq> ''&&''" "s \<noteq> ''::''" "s \<noteq> ''!''"
          by blast
        then show ?thesis
        proof cases
          case SingleRef
          show ?thesis unfolding tokens SingleRef
            using refs[unfolded type_reader_expands_def, rule_format, of tail]
            by (simp add: bypass[unfolded ty_sym_def] id_def del: read_type.simps)
        next
          case DoubleRef
          show ?thesis unfolding tokens DoubleRef
            using Suc.IH[of "ty_sym ''&'' # tail"]
            by (simp add: ty_sym_def shared[unfolded ty_sym_def] apfst_def id_def option.map_comp comp_def map_prod_def case_prod_unfold split: option.splits prod.splits del: read_type.simps)
        next
          case Absolute
          show ?thesis unfolding tokens Absolute
            using path[unfolded type_reader_expands_def, rule_format, of "ty_sym ''::'' # tail"]
            by (simp add: path_abs[unfolded ty_sym_def] ty_sym_def id_def del: read_type.simps)
        next
          case Never
          show ?thesis unfolding tokens Never by simp
        next
          case Other
          show ?thesis unfolding tokens using Other by (simp add: ty_sym_def split: if_splits)
        qed
      qed (simp_all add: Cons Atom)
    next
      case (Group d args)
      have tokens: "ts = Group d args # tail" unfolding Cons Group ..
      show ?thesis
      proof (cases d)
        case Round
        show ?thesis unfolding tokens Round
          using one_comma_part_enough[of args]
          by (simp add: type_csv_expands expand_type_tokens_def[symmetric] mapped_expanded_types[OF reader]
                option.map_comp comp_def id_def cong: list.case_cong split: option.splits list.splits)
      next
        case Square
        have raw: "read_type (Suc fuel) tab (Group Square args # rest) = slice_array_type_reader ?reader args rest"
          for args rest by (subst read_type.simps(2); simp only: list.case lexeme.case delim.case slice_array_type_reader_def)
        show ?thesis unfolding tokens Square expand_type_group_token raw
          by (rule slice_array_type_expands[OF reader])
      qed (simp add: tokens expand_type_group_token)
    qed
  qed
qed

end

end
