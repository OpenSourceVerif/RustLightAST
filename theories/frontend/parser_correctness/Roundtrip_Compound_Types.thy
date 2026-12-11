theory Roundtrip_Compound_Types
  imports Roundtrip_Generic_Types Roundtrip_Decimals
begin

context begin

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

definition reference_lifetime_valid where
  "reference_lifetime_valid tab l =
    (case l of None \<Rightarrow> True | Some (s,a) \<Rightarrow> printed_identifier s \<and>
       read_lifetime tab (Atom NameTok (CHR 0x27 # s)) = Some a \<and> symbol tab s \<noteq> None)"

private lemma reference_lifetime_parsed:
  assumes "reference_lifetime_valid tab l" "l = Some (s,a)"
  shows "read_lifetime tab (Atom NameTok (CHR 0x27 # s)) = Some a"
  using assms unfolding reference_lifetime_valid_def by simp

private lemma ampersand_starts_reference_target:
  "starts_reference_target tab (prepend_reference ts @ tail)"
proof -
  obtain word more where "prepend_reference ts = Atom PunctTok word # more" by (rule prepend_reference_head)
  then show ?thesis by simp
qed

private lemma type_form_at_reference_target:
  assumes "printed_type_form_valid tab f"
  shows "starts_reference_target tab (printed_type_form_tokens f @ tail)"
proof (cases f)
  case (ScalarTypeForm t)
  have "scalar_type t" using assms unfolding ScalarTypeForm by simp
  then show ?thesis unfolding ScalarTypeForm printed_type_form_tokens.simps
    by (cases t; simp add: integer_type_text_def int_types_def split: int_ty.splits)
next
  case (PathTypeForm p)
  have "plain_path_valid tab p" using assms unfolding PathTypeForm by (simp add: plain_type_valid_def)
  show ?thesis
  proof (cases p)
    case (PlainRelative ns)
    obtain s i rest where names: "ns = (s,i) # rest"
      using \<open>plain_path_valid tab p\<close> unfolding PlainRelative by (cases ns; auto)
    have ident: "ty_ident s" using \<open>plain_path_valid tab p\<close> unfolding PlainRelative names
      by (simp add: written_path_names_def)
    have name: "s \<noteq> ''mut''" "hd s \<noteq> CHR 0x27" using ident unfolding ty_ident_def by auto
    show ?thesis unfolding PathTypeForm PlainRelative names using name by simp
  next
    case (PlainAbsolute root ns)
    then show ?thesis unfolding PathTypeForm by (simp add: ty_sym_def)
  qed
qed

private lemma flat_prepend_reference:
  assumes "flat_chunk (ty_sym sep) ts" "sep \<noteq> ''&''" "sep \<noteq> ''&&''"
  shows "flat_chunk (ty_sym sep) (prepend_reference ts)"
  using assms
proof (induction ts)
  case Nil
  then show ?case by (simp add: flat_chunk_def ty_sym_def)
next
  case (Cons t ts)
  show ?case
  proof (cases t)
    case (Atom k s)
    then show ?thesis using Cons by (cases k; auto simp: flat_chunk_def ty_sym_def)
  next
    case (Group d body)
    then show ?thesis using Cons.prems by (simp add: flat_chunk_def ty_sym_def)
  qed
qed

datatype compound_type_form =
    SimpleType printed_type_form
  | TupleType "compound_type_form list"
  | CallableType "compound_type_form list" compound_type_form
  | SliceType compound_type_form
  | ArrayType compound_type_form nat
  | GenericType type_path_tree ty
  | ReferenceType "(string \<times> lt) option" mut compound_type_form

fun compound_type_valid where
  "compound_type_valid tab (GenericType f t) = (type_path_tree_valid tab f \<and> type_path_tree_ast tab f = t)"
| "compound_type_valid tab (SimpleType t) = printed_type_form_valid tab t"
| "compound_type_valid tab (TupleType ts) = (ts \<noteq> [] \<and> list_all (compound_type_valid tab) ts)"
| "compound_type_valid tab (CallableType args ret) =
    (symbol tab ''dyn'' \<noteq> None \<and> symbol tab ''Fn'' \<noteq> None \<and>
      list_all (compound_type_valid tab) args \<and> compound_type_valid tab ret)"
| "compound_type_valid tab (SliceType t) = compound_type_valid tab t"
| "compound_type_valid tab (ArrayType t n) = compound_type_valid tab t"
| "compound_type_valid tab (ReferenceType l m t) =
    (reference_lifetime_valid tab l \<and> (m = Mut \<longrightarrow> symbol tab ''mut'' \<noteq> None) \<and> compound_type_valid tab t)"

fun compound_type_ast where
  "compound_type_ast (GenericType f t) = t"
| "compound_type_ast (SimpleType t) = printed_type_form_ast t"
| "compound_type_ast (TupleType ts) = TyTuple (map compound_type_ast ts)"
| "compound_type_ast (CallableType args ret) = TyDynFn (map compound_type_ast args) (compound_type_ast ret)"
| "compound_type_ast (SliceType t) = TySlice (compound_type_ast t)"
| "compound_type_ast (ArrayType t n) = TyArray (compound_type_ast t) n"
| "compound_type_ast (ReferenceType l m t) = TyRef (map_option snd l) m (compound_type_ast t)"

definition type_tuple_chunks where
  "type_tuple_chunks chunks = chunks @ (if length chunks = 1 then [[]] else [])"

fun compound_type_tokens where
  "compound_type_tokens (GenericType f t) = complete_type_prefix_tokens (type_path_tree_prefix f)"
| "compound_type_tokens (SimpleType t) = printed_type_form_tokens t"
| "compound_type_tokens (TupleType ts) =
     [Group Round (join_tokens (ty_sym '','') (type_tuple_chunks (map compound_type_tokens ts)))]"
| "compound_type_tokens (CallableType args ret) =
    [token_name ''dyn'', token_name ''Fn'', Group Round (join_tokens (ty_sym '','') (map compound_type_tokens args)),
      ty_sym ''->''] @ compound_type_tokens ret"
| "compound_type_tokens (SliceType t) = [Group Square (compound_type_tokens t)]"
| "compound_type_tokens (ArrayType t n) =
     [Group Square (compound_type_tokens t @ [ty_sym '';'', Atom LiteralTok (decimal_text n)])]"

| "compound_type_tokens (ReferenceType l m t) = reference_type_tokens l m (compound_type_tokens t)"

private lemma compound_type_at_reference_target:
  "compound_type_valid tab t \<Longrightarrow> starts_reference_target tab (compound_type_tokens t @ tail)"
  by (cases t; simp add: type_form_at_reference_target reference_type_tokens_def ampersand_starts_reference_target type_path_tree_reference_target token_name_def ty_sym_def)

private lemma prepend_reference_nonempty:
  "prepend_reference ts \<noteq> []"
proof -
  obtain word more where "prepend_reference ts = Atom PunctTok word # more" by (rule prepend_reference_head)
  then show ?thesis by simp
qed

lemma compound_type_tokens_nonempty:
  "compound_type_valid tab t \<Longrightarrow> compound_type_tokens t \<noteq> []"
  by (cases t; simp add: type_form_tokens_nonempty reference_type_tokens_def prepend_reference_nonempty complete_path_tree_nonempty)

private lemma span_prepend_reference:
  assumes span: "angle_span (ty_sym sep) 0 ts = Some 0" and fixed: "sep \<noteq> ''&''" "sep \<noteq> ''&&''"
  shows "angle_span (ty_sym sep) 0 (prepend_reference ts) = Some 0"
  using span
proof (induction ts)
  case Nil
  then show ?case using fixed by (simp add: ty_sym_def)
next
  case (Cons t tail)
  show ?case
  proof (cases t)
    case (Atom kind word)
    then show ?thesis using Cons.prems Cons.IH fixed by (cases kind; simp add: ty_sym_def Let_def split: if_splits)
  qed (use Cons.prems fixed in \<open>simp add: ty_sym_def\<close>)
qed

lemma compound_type_span:
  assumes valid: "compound_type_valid tab t"
    and name: "sep \<notin> {''!'', ''::'', ''&'', ''&&'', ''<'', ''<<'', ''>'', ''>>'', ''->''}"
  shows "angle_span (ty_sym sep) 0 (compound_type_tokens t) = Some 0"
  using valid
proof (induction t)
  case (SimpleType x)
  have form: "printed_type_form_valid tab x" using SimpleType.prems by simp
  have "flat_chunk (ty_sym sep) (printed_type_form_tokens x)"
    by (rule flat_type_form[OF form]; use name in simp_all)
  then show ?case unfolding compound_type_tokens.simps by (rule flat_chunk_angle_span)
next
  case (ReferenceType l m t)
  have child: "angle_span (ty_sym sep) 0 (compound_type_tokens t) = Some 0" using ReferenceType by simp
  have prefix: "angle_span (ty_sym sep) 0 (reference_lifetime_tokens l @ reference_mut_tokens m @ compound_type_tokens t) = Some 0"
    using child by (cases l; cases m; simp add: reference_lifetime_tokens_def ty_sym_def split: prod.splits)
  show ?case unfolding compound_type_tokens.simps reference_type_tokens_def
    by (rule span_prepend_reference[OF prefix]; use name in simp_all)
next
  case (CallableType args ret)
  have result: "angle_span (ty_sym sep) 0 (compound_type_tokens ret) = Some 0"
    using CallableType by simp
  show ?case using result name
    by (simp add: token_name_def ty_sym_def)
next
  case (GenericType f t)
  show ?case unfolding compound_type_tokens.simps
    by (rule complete_type_path_tree_span; use name in simp_all)
qed (simp_all add: ty_sym_def)

lemma compound_type_opaque:
  assumes "compound_type_valid tab t" "sep \<notin> {''!'', ''::'', ''&'', ''&&'', ''<'', ''<<'', ''>'', ''>>'', ''->''}"
  shows "opaque_angle_chunk (ty_sym sep) 0 (compound_type_tokens t)"
  by (rule zero_angle_span_opaque[OF compound_type_span[OF assms]])

lemma compound_type_no_top_level_separator:
  assumes valid: "compound_type_valid tab t" and sep: "sep = '';'' \<or> sep = ''=''"
  shows "ty_sym sep \<notin> set (compound_type_tokens t)"
  using valid
proof (induction t)
  case (SimpleType x)
  have form: "printed_type_form_valid tab x" using SimpleType.prems by simp
  have "flat_chunk (ty_sym sep) (printed_type_form_tokens x)" by (rule flat_type_form[OF form]; use sep in auto)
  then show ?case by (auto simp: flat_chunk_def list_all_iff ty_sym_def)
next
  case (ReferenceType l m t)
  have rest: "ty_sym sep \<notin> set (compound_type_tokens t)" using ReferenceType by simp
  have prefix: "ty_sym sep \<notin> set (reference_lifetime_tokens l @ reference_mut_tokens m @ compound_type_tokens t)"
    using rest by (cases l; cases m; simp add: reference_lifetime_tokens_def ty_sym_def split: prod.splits)
  have prepend: "ty_sym sep \<notin> set (prepend_reference ts)" if "ty_sym sep \<notin> set ts" for ts
    using that
  proof (induction ts)
    case Nil
    then show ?case using sep by (auto simp: ty_sym_def)
  next
    case (Cons first more)
    show ?case
    proof (cases first)
      case (Atom kind word)
      then show ?thesis using Cons sep by (cases kind; auto simp: ty_sym_def split: if_splits)
    qed (use Cons sep in \<open>auto simp: ty_sym_def\<close>)
  qed
  show ?case unfolding compound_type_tokens.simps reference_type_tokens_def by (rule prepend[OF prefix])
next
  case (CallableType args ret)
  show ?case using CallableType sep by (auto simp: token_name_def ty_sym_def)
next
  case (GenericType f t)
  show ?case unfolding compound_type_tokens.simps
    by (rule no_separator_punct_in_path_tree; use sep in auto)
qed (simp_all add: ty_sym_def)

private lemma read_type_tuple_arguments:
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

private lemma read_compound_type_with_cost:
  assumes valid: "compound_type_valid tab t" and fuel: "reference_type_cost (compound_type_tokens t) \<le> n"
    and boundary: "tail = [] \<or> (\<exists>sep rest. (sep = '';'' \<or> sep = ''='') \<and> tail = ty_sym sep # rest) \<or> (\<exists>b rest. tail = Group Curly b # rest)"
  shows "read_type n tab (compound_type_tokens t @ tail) = Some (compound_type_ast t,tail)"
  using valid fuel boundary
proof (induction t arbitrary: n tail)
  case (SimpleType form)
  have some: "printed_type_form_valid tab form" using SimpleType.prems(1) by simp
  obtain first rest where tokens: "compound_type_tokens (SimpleType form) = first # rest"
    using compound_type_tokens_nonempty[OF SimpleType.prems(1)]
    by (cases "compound_type_tokens (SimpleType form)"; auto)
  have positive: "0 < reference_type_cost (compound_type_tokens (SimpleType form))"
    unfolding tokens by (cases first; simp_all)
  obtain k where fuel: "n = Suc k" using positive SimpleType.prems(2) by (cases n; auto)
  from SimpleType.prems(3) show ?case
  proof (elim disjE)
    assume tail: "tail = []"
    show ?thesis unfolding tail fuel compound_type_ast.simps compound_type_tokens.simps append_Nil2
      by (rule read_type_form_terminal[OF some])
  next
    assume "\<exists>sep rest. (sep = '';'' \<or> sep = ''='') \<and> tail = ty_sym sep # rest"
    then obtain sep rest where tail: "tail = ty_sym sep # rest" and sep: "sep = '';'' \<or> sep = ''=''" by blast
    show ?thesis unfolding tail fuel compound_type_ast.simps compound_type_tokens.simps
      by (rule read_type_form_before_delimiter[OF some sep])
  next
    assume "\<exists>b rest. tail = Group Curly b # rest"
    then obtain b rest where tail: "tail = Group Curly b # rest" by blast
    show ?thesis unfolding tail fuel compound_type_ast.simps compound_type_tokens.simps
      by (rule read_type_form_before_body[OF some])
  qed
next
  case (TupleType types)
  let ?parts = "map compound_type_tokens types"
  let ?args = "join_tokens (ty_sym '','') (type_tuple_chunks ?parts)"
  have valid: "list_all (compound_type_valid tab) types" and types: "types \<noteq> []"
    using TupleType.prems(1) by simp_all
  have leaves: "list_all (\<lambda>xs. xs \<noteq> [] \<and> opaque_angle_chunk (ty_sym '','') 0 xs) ?parts"
    unfolding list_all_iff
  proof (intro ballI)
    fix xs assume "xs \<in> set ?parts"
    then obtain t where t: "t \<in> set types" "xs = compound_type_tokens t" by auto
    have a: "compound_type_valid tab t" using valid t(1) unfolding list_all_iff by blast
    have flat: "opaque_angle_chunk (ty_sym '','') 0 (compound_type_tokens t)"
      by (rule compound_type_opaque[OF a]; simp_all)
    show "xs \<noteq> [] \<and> opaque_angle_chunk (ty_sym '','') 0 xs" unfolding t(2)
      using compound_type_tokens_nonempty[OF a] flat by simp
  qed
  have parts: "?parts \<noteq> []" using types by simp
  have bound: "2 * Suc (weight ?args) \<le> n"
    using TupleType.prems(2) by (simp add: weight_def ty_sym_def)
  obtain k where fuel: "n = Suc k" using bound by (cases n; auto)
  have each: "whole (read_type k tab) (compound_type_tokens child) = Some (compound_type_ast child)"
    if child: "child \<in> set types" for child
  proof -
    have child_valid: "compound_type_valid tab child" using valid child unfolding list_all_iff by blast
    have member: "compound_type_tokens child \<in> set (type_tuple_chunks ?parts)"
      using child unfolding type_tuple_chunks_def by simp
    have sized: "2 * weight (compound_type_tokens child) \<le> k"
      using weight_join_contains[OF member, of "ty_sym '',''"] bound unfolding fuel by arith
    have cost: "reference_type_cost (compound_type_tokens child) \<le> k"
      using reference_type_cost_bound[of "compound_type_tokens child"] sized unfolding weight_def by arith
    have next_read: "read_type k tab (compound_type_tokens child) = Some (compound_type_ast child,[])"
      using TupleType.IH[OF child child_valid cost, of "[]"] by simp
    show ?thesis unfolding whole_def by (simp only: next_read option.case prod.case list.case)
  qed
  have read: "ty_map_options (whole (read_type k tab)) (ty_csv ?args) = Some (map compound_type_ast types)"
    unfolding read_type_tuple_arguments(1)[OF leaves parts]
  proof (rule read_complete_list[where reader="whole (read_type k tab)" and encode=compound_type_tokens and expected=compound_type_ast])
    show "list_all (\<lambda>t. whole (read_type k tab) (compound_type_tokens t) = Some (compound_type_ast t)) types"
      unfolding list_all_iff using each by blast
  qed
  have singleton: "ty_parts (ty_sym '','') ?args \<noteq> [?args]" if "map compound_type_ast types = [t]" for t
  proof -
    have "length ?parts = 1" using arg_cong[OF that, where f=length] by simp
    then show ?thesis by (rule read_type_tuple_arguments(2)[OF leaves parts])
  qed
  show ?case unfolding compound_type_tokens.simps compound_type_ast.simps fuel append_Cons append_Nil
    by (rule read_tuple_type[OF read _ singleton]; simp add: types)
next
  case (CallableType args ret)
  let ?pieces = "map compound_type_tokens args"
  let ?args = "join_tokens (ty_sym '','') ?pieces"
  have arguments: "list_all (compound_type_valid tab) args" and result: "compound_type_valid tab ret"
    using CallableType.prems(1) by simp_all
  have terminal: "[] = [] \<or> (\<exists>sep rest. (sep = '';'' \<or> sep = ''='') \<and> [] = ty_sym sep # rest) \<or>
      (\<exists>b rest. [] = Group Curly b # rest)" by simp
  have nonempty_pieces: "list_all (\<lambda>ts. ts \<noteq> [] \<and> opaque_angle_chunk (ty_sym '','') 0 ts) ?pieces"
    using arguments by (auto simp: list_all_iff intro!: compound_type_tokens_nonempty compound_type_opaque)
  have split: "ty_csv ?args = ?pieces" by (rule csv_of_angle_chunks[OF nonempty_pieces])
  have spent: "2 * weight ?args + 8 + reference_type_cost (compound_type_tokens ret) \<le> n"
    using CallableType.prems(2) by (simp add: token_name_def ty_sym_def weight_def; arith)
  have positive: "0 < n" using spent by arith
  then obtain k where n: "n = Suc k" by (cases n; auto)
  have child_read: "whole (read_type k tab) (compound_type_tokens x) = Some (compound_type_ast x)"
    if x: "x \<in> set args" for x
  proof -
    have good: "compound_type_valid tab x" using arguments x unfolding list_all_iff by blast
    have member: "compound_type_tokens x \<in> set ?pieces" using x by simp
    have bound: "reference_type_cost (compound_type_tokens x) \<le> k"
      using weight_join_contains[OF member, of "ty_sym '',''"] reference_type_cost_bound[of "compound_type_tokens x"]
        spent unfolding n weight_def by arith
    have read: "read_type k tab (compound_type_tokens x) = Some (compound_type_ast x,[])"
      using CallableType.IH(1)[OF x good bound terminal] by simp
    show ?thesis by (simp only: whole_def read option.case prod.case list.case)
  qed
  have args: "ty_map_options (whole (read_type k tab)) (ty_csv ?args) = Some (map compound_type_ast args)"
    unfolding split
    by (rule read_complete_list[where reader="whole (read_type k tab)" and encode=compound_type_tokens and expected=compound_type_ast];
         simp add: list_all_iff child_read)
  have enough: "reference_type_cost (compound_type_tokens ret) \<le> k" using spent unfolding n by arith
  have parsed: "read_type k tab (compound_type_tokens ret @ tail) = Some (compound_type_ast ret,tail)"
    by (rule CallableType.IH(2)[OF result enough CallableType.prems(3)])
  show ?case unfolding n compound_type_ast.simps compound_type_tokens.simps append_Cons append_Nil
    by (subst read_type.simps(2); simp add: token_name_def ty_sym_def args[unfolded ty_sym_def] parsed del: read_type.simps)
next
  case (SliceType t)
  have child: "compound_type_valid tab t" using SliceType.prems(1) by simp
  have bound: "2 * Suc (weight (compound_type_tokens t)) \<le> n" using SliceType.prems(2) by (simp add: weight_def ty_sym_def)
  obtain k where fuel: "n = Suc k" using bound by (cases n; auto)
  have small: "2 * weight (compound_type_tokens t) \<le> k" using bound unfolding fuel by arith
  have cost: "reference_type_cost (compound_type_tokens t) \<le> k"
    using reference_type_cost_bound[of "compound_type_tokens t"] small unfolding weight_def by arith
  have result: "whole (read_type k tab) (compound_type_tokens t) = Some (compound_type_ast t)"
    unfolding whole_def using SliceType.IH[OF child cost, of "[]"] by simp
  have split: "ty_parts (ty_sym '';'') (compound_type_tokens t) = [compound_type_tokens t]"
  proof -
    have flat: "list_all (opaque_angle_chunk (ty_sym '';'') 0) [compound_type_tokens t]"
      using compound_type_opaque[OF child,of "'';''"] by simp
    show ?thesis using split_angle_joined_parts[of "ty_sym '';''" "[compound_type_tokens t]"] flat
      by (simp add: ty_sym_def)
  qed
  show ?case unfolding compound_type_tokens.simps compound_type_ast.simps fuel append_Cons append_Nil
    by (rule read_slice_type[OF split result])
next
  case (ArrayType t len)
  have child: "compound_type_valid tab t" using ArrayType.prems(1) by simp
  let ?body = "compound_type_tokens t"
  let ?size = "Atom LiteralTok (decimal_text len)"
  let ?semi = "ty_sym '';''"
  have group: "ty_node_count (Group Square (?body @ [?semi,?size])) = Suc (weight (?body @ [?semi,?size]))"
    by (simp add: weight_def)
  have other: "Group Square (?body @ [?semi,?size]) \<noteq> ty_sym ''&''" by (simp add: ty_sym_def)
  have sized: "reference_type_cost (compound_type_tokens (ArrayType t len)) = 2 * Suc (weight (?body @ [?semi,?size]))"
    by (simp only: compound_type_tokens.simps reference_type_cost.simps other if_False group add_0)
  have bound: "2 * Suc (weight ?body) \<le> n" using ArrayType.prems(2) unfolding sized by (simp; arith)
  obtain k where fuel: "n = Suc k" using bound by (cases n; auto)
  have small: "2 * weight ?body \<le> k" using bound unfolding fuel by arith
  have cost: "reference_type_cost ?body \<le> k"
    using reference_type_cost_bound[of ?body] small unfolding weight_def by arith
  have result: "whole (read_type k tab) ?body = Some (compound_type_ast t)"
    unfolding whole_def using ArrayType.IH[OF child cost, of "[]"] by simp
  have flat: "list_all (opaque_angle_chunk ?semi 0) [?body,[?size]]"
    proof -
      have atom: "angle_span ?semi 0 [?size] = Some 0" by (simp add: ty_sym_def)
      show ?thesis using compound_type_opaque[OF child, of "'';''"] zero_angle_span_opaque[OF atom] by simp
    qed
  have split: "ty_parts ?semi (?body @ [?semi,?size]) = [?body,[?size]]"
    using split_angle_joined_parts[of ?semi "[?body,[?size]]"] flat by (simp add: ty_sym_def)
  show ?case unfolding compound_type_tokens.simps compound_type_ast.simps fuel append_Cons append_Nil
    by (rule read_array_type[OF split result decode_decimal])
next
  case (GenericType f t)
  have valid: "type_path_tree_valid tab f" and ast: "type_path_tree_ast tab f = t" using GenericType.prems(1) by simp_all
  have bound: "type_path_tree_depth f \<le> n"
    using complete_type_path_tree_weight[OF valid] GenericType.prems(2)
    by (simp only: compound_type_tokens.simps path_tree_type_cost; arith)
  have safe_sep: "path_end (ty_sym sep # rest)" if "sep \<noteq> ''::''" for sep rest
  proof (cases rest)
    case Nil
    then show ?thesis by (simp add: ty_sym_def)
  next
    case (Cons x xs)
    show ?thesis
    proof (cases x)
      case (Atom kind s)
      then show ?thesis using that unfolding Cons by (cases kind; simp add: ty_sym_def)
    qed (use Cons in \<open>simp add: ty_sym_def\<close>)
  qed
  from GenericType.prems(3) have "path_end tail \<and> ty_open_angles tail = None"
  proof (elim disjE)
    assume "tail = []"
    then show ?thesis by simp
  next
    assume "\<exists>sep rest. (sep = '';'' \<or> sep = ''='') \<and> tail = ty_sym sep # rest"
    then obtain sep rest where sep: "sep = '';'' \<or> sep = ''=''" and tail: "tail = ty_sym sep # rest" by blast
    have sep_end: "sep \<noteq> ''::''" using sep by auto
    show ?thesis using safe_sep[OF sep_end, of rest] sep unfolding tail by (auto simp: ty_sym_def)
  next
    assume "\<exists>group rest. tail = Group Curly group # rest"
    then show ?thesis by auto
  qed
  then have boundary: "path_end tail" "ty_open_angles tail = None" by auto
  show ?case unfolding compound_type_tokens.simps compound_type_ast.simps ast[symmetric]
    by (rule read_type_path_tree_at_boundary[OF valid bound boundary])
next
  case (ReferenceType l m t)
  have child: "compound_type_valid tab t" and lifetime: "reference_lifetime_valid tab l" using ReferenceType.prems(1) by simp_all
  let ?ts = "compound_type_tokens t"
  have enough: "Suc (reference_type_cost ?ts) \<le> n"
    using ReferenceType.prems(2) reference_type_tokens_cost[of ?ts l m] by simp
  obtain k where fuel: "n = Suc k" using enough by (cases n; auto)
  have bound: "reference_type_cost ?ts \<le> k" using enough unfolding fuel by simp
  have child_read: "read_type k tab (?ts @ tail) = Some (compound_type_ast t,tail)"
    by (rule ReferenceType.IH[OF child bound ReferenceType.prems(3)])
  have parsed: "read_type (Suc k) tab (reference_type_tokens l m (?ts @ tail)) =
      Some (TyRef (map_option snd l) m (compound_type_ast t),tail)"
    by (rule canonical_reference_reader[OF compound_type_at_reference_target[OF child]
          reference_lifetime_parsed[OF lifetime] child_read])
  have stops: "tail = [] \<or> (\<exists>a more. tail = a # more \<and> a \<noteq> ty_sym ''&'' \<and> a \<noteq> ty_sym ''&&'')"
    using ReferenceType.prems(3) by (auto simp: ty_sym_def)
  have same: "reference_type_tokens l m (?ts @ tail) = reference_type_tokens l m ?ts @ tail"
    unfolding reference_type_tokens_def
    by (simp only: append_assoc[symmetric] prepend_reference_append[OF stops])
  show ?case unfolding fuel compound_type_tokens.simps compound_type_ast.simps
    using parsed unfolding same .
qed

lemma read_compound_type_at_boundary:
  assumes valid: "compound_type_valid tab t" and fuel: "2 * weight (compound_type_tokens t) \<le> n"
    and boundary: "tail = [] \<or> (\<exists>sep rest. (sep = '';'' \<or> sep = ''='') \<and> tail = ty_sym sep # rest) \<or> (\<exists>b rest. tail = Group Curly b # rest)"
  shows "read_type n tab (compound_type_tokens t @ tail) = Some (compound_type_ast t,tail)"
proof (rule read_compound_type_with_cost[OF valid _ boundary])
  show "reference_type_cost (compound_type_tokens t) \<le> n"
    using reference_type_cost_bound[of "compound_type_tokens t"] fuel unfolding weight_def by arith
qed

lemma read_compound_type_before_semicolon:
  assumes valid: "compound_type_valid tab t" and fuel: "2 * weight (compound_type_tokens t) \<le> Suc k"
  shows "read_type (Suc k) tab (compound_type_tokens t @ ty_sym '';'' # rest) =
     Some (compound_type_ast t,ty_sym '';'' # rest)"
  by (rule read_compound_type_at_boundary[OF valid fuel]; blast)

definition reference_lifetime_text where
  "reference_lifetime_text l =
    (case l of None \<Rightarrow> [] | Some (s,a) \<Rightarrow> CHR 0x27 # s @ '' '')"

private lemma print_reference_lifetime:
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

fun compound_type_text where
  "compound_type_text (GenericType f t) = complete_type_prefix_text (type_path_tree_prefix f)"
| "compound_type_text (SimpleType t) = printed_type_form_text t"
| "compound_type_text (TupleType ts) = tuple_text (map compound_type_text ts)"
| "compound_type_text (CallableType xs ret) =
    ''dyn Fn'' @ parens (comma_join (map compound_type_text xs)) @ '' -> '' @ compound_type_text ret"
| "compound_type_text (SliceType t) = enclosure ''['' '']'' (compound_type_text t)"
| "compound_type_text (ArrayType t n) = enclosure ''['' '']'' (compound_type_text t @ ''; '' @ decimal_text n)"
| "compound_type_text (ReferenceType l m t) = ''&'' @ reference_header_text l m @ compound_type_text t"

private lemma callable_argument_smaller [termination_simp]:
  assumes "x \<in> set xs"
  shows "size x < Suc (size_list size xs + size (ret :: compound_type_form))"
proof -
  have "size x \<le> size_list size xs" by (rule size_list_estimation'[OF assms order_refl])
  then show ?thesis by arith
qed

fun compound_type_steps_with_refs where
  "compound_type_steps_with_refs k (GenericType f t) = length (reference_ampersands k) + complete_type_prefix_steps (type_path_tree_prefix f)"
| "compound_type_steps_with_refs k (SimpleType t) =
    length (reference_ampersands k) + printed_type_form_steps t"
| "compound_type_steps_with_refs k (TupleType ts) =
    length (reference_ampersands k) + tuple_scan_steps (map (compound_type_steps_with_refs 0) ts)"
| "compound_type_steps_with_refs k (CallableType xs ret) =
    length (reference_ampersands k) + (8 + comma_list_steps id (map (compound_type_steps_with_refs 0) xs) +
      compound_type_steps_with_refs 0 ret)"
| "compound_type_steps_with_refs k (SliceType t) =
    length (reference_ampersands k) + (compound_type_steps_with_refs 0 t + 2)"
| "compound_type_steps_with_refs k (ArrayType t n) =
    length (reference_ampersands k) + (compound_type_steps_with_refs 0 t + 5)"
| "compound_type_steps_with_refs k (ReferenceType l m t) =
    (if l = None \<and> m = Shared then compound_type_steps_with_refs (Suc k) t
      else length (reference_ampersands (Suc k)) + (reference_header_steps l m + compound_type_steps_with_refs 0 t))"

abbreviation compound_type_steps where
  "compound_type_steps \<equiv> compound_type_steps_with_refs 0"

lemma print_compound_type:
  assumes "compound_type_valid tab f"
  shows "type_text tab (compound_type_ast f) = compound_type_text f"
  using assms
proof (induction f)
  case (SimpleType t)
  then show ?case by (simp add: print_type_form)
next
  case (GenericType f t)
  then show ?case using print_type_path_tree[of tab f] by simp
next
  case (TupleType ts)
  have valid: "list_all (compound_type_valid tab) ts" using TupleType.prems by simp
  have parts: "map (type_text tab) (map compound_type_ast ts) = map compound_type_text ts"
    unfolding map_map
  proof (rule map_cong[OF refl])
    fix x assume x: "x \<in> set ts"
    have x_valid: "compound_type_valid tab x" using valid x unfolding list_all_iff by blast
    show "(type_text tab \<circ> compound_type_ast) x = compound_type_text x"
      by (simp only: comp_apply TupleType.IH[OF x x_valid])
  qed
  show ?case by (simp only: compound_type_ast.simps compound_type_text.simps type_text.simps parts)
next
  case (CallableType xs ret)
  have valid: "list_all (compound_type_valid tab) xs" and ret: "compound_type_valid tab ret" using CallableType.prems by simp_all
  have parts: "map (type_text tab) (map compound_type_ast xs) = map compound_type_text xs"
    unfolding map_map
  proof (rule map_cong[OF refl])
    fix t assume t: "t \<in> set xs"
    have good: "compound_type_valid tab t" using valid t unfolding list_all_iff by blast
    show "(type_text tab \<circ> compound_type_ast) t = compound_type_text t"
      by (simp only: comp_apply CallableType.IH(1)[OF t good])
  qed
  show ?case by (simp only: compound_type_ast.simps compound_type_text.simps type_text.simps parts CallableType.IH(2)[OF ret])
next
  case (ReferenceType l m t)
  have lifetime: "reference_lifetime_valid tab l" and child: "compound_type_valid tab t" using ReferenceType.prems by simp_all
  show ?case using ReferenceType.IH[OF child] print_reference_lifetime[OF lifetime]
    by (simp add: reference_header_text_def)
qed simp_all

lemma compound_type_start:
  assumes "compound_type_valid tab f"
  shows "\<exists>c cs. compound_type_text f = c # cs \<and> \<not> lx_space c"
proof (cases f)
  case (SimpleType x)
  have x: "printed_type_form_valid tab x" using assms unfolding SimpleType by simp
  show ?thesis unfolding SimpleType compound_type_text.simps by (rule type_form_starts[OF x])
next
  case (TupleType ts)
  have open_round: "\<exists>tail. tuple_text payload = CHR ''('' # tail" for payload
  proof (cases payload)
    case Nil
    then show ?thesis by (simp add: parens_def enclosure_def)
  next
    case (Cons x xs)
    then show ?thesis by (cases xs; simp add: parens_def enclosure_def)
  qed
  obtain tail where shape: "tuple_text (map compound_type_text ts) = CHR ''('' # tail"
    using open_round[of "map compound_type_text ts"] by blast
  show ?thesis unfolding TupleType compound_type_text.simps shape
    by (intro exI[of _ "CHR ''(''"] exI[of _ tail]; simp add: lx_space_def)
next
  case (GenericType tree t)
  have valid: "type_path_tree_valid tab tree" using assms unfolding GenericType by simp
  obtain c cs where head: "complete_type_prefix_text (type_path_tree_prefix tree) = c # cs"
     and nonspace: "\<not> lx_space c" by (rule type_path_tree_character_start[OF valid])
  show ?thesis unfolding GenericType compound_type_text.simps using head nonspace by blast
qed (simp_all add: enclosure_def lx_space_def)

private lemma tuple_chunks_have_trailing_comma:
  "join_tokens (ty_sym '','') (type_tuple_chunks xs) = tuple_argument_tokens xs"
proof (cases "length xs = 1")
  case True
  then obtain x where x: "xs = [x]" by (cases xs; auto)
  show ?thesis by (simp add: x type_tuple_chunks_def tuple_argument_tokens_def)
next
  case False
  then show ?thesis by (simp add: type_tuple_chunks_def tuple_argument_tokens_def)
qed

private lemma scan_compound_type_semi:
  "lx_scan (Suc n) (CHR '';'' # rest) a st = lx_scan n rest (ty_sym '';'' # a) st"
  by (cases rest; subst lx_scan.simps; simp add: lx_next_def lx_space_def lx_name_start_def lx_digit_def
      lx_punctuation_def lx_delim_def spelling_view_def Let_def ty_sym_def del: lx_scan.simps)

private fun extra_references where
  "extra_references 0 ts = ts"
| "extra_references (Suc k) ts = prepend_reference (extra_references k ts)"

private lemma extra_references_push:
  "extra_references k (prepend_reference ts) = extra_references (Suc k) ts"
  by (induction k; simp)

private lemma extra_reference_run:
  assumes "ts = [] \<or> (\<exists>a more. ts = a # more \<and> a \<noteq> ty_sym ''&'' \<and> a \<noteq> ty_sym ''&&'')"
  shows "extra_references k ts = reference_ampersands k @ ts"
  by (induction k; simp add: prepend_reference_run[OF assms])

private lemma scans_with_ampersands:
  assumes scanned: "scans_as steps txt ts"
    and head: "txt = c # cs" "c \<noteq> CHR ''&''" "c \<noteq> CHR ''=''"
  shows "scans_as (length (reference_ampersands k) + steps)
    (replicate k (CHR ''&'') @ txt) (reference_ampersands k @ ts)"
  unfolding scans_as_def
proof (intro allI impI)
  fix n :: nat and b :: char and rest :: string and a :: "lexeme list" and st :: "(delim \<times> lexeme list) list"
  assume b: "b = CHR '' '' \<or> b = CHR '')'' \<or> b = CHR '';'' \<or> b = CHR '','' \<or> b = CHR '']''"
  have body: "lx_scan (steps + n) (txt @ b # rest) (rev (reference_ampersands k) @ a) st =
     lx_scan n (b # rest) (rev ts @ rev (reference_ampersands k) @ a) st"
    by (rule scans[OF scanned b])
  show "lx_scan (length (reference_ampersands k) + steps + n)
       ((replicate k (CHR ''&'') @ txt) @ b # rest) a st =
     lx_scan n (b # rest) (rev (reference_ampersands k @ ts) @ a) st"
    by (simp only: add.assoc append_assoc head(1) append_Cons rev_append
        scan_reference_run[OF head(2,3)] body[unfolded head(1) append_Cons])
qed

private lemma scans_after_reference_prefix:
  assumes token: "\<And>n rest a st. lx_scan (Suc n) (prefix @ CHR '' '' # rest) a st =
      lx_scan n (CHR '' '' # rest) (first # a) st"
    and target: "txt = c # cs" "\<not> lx_space c"
    and body: "scans_as steps txt ts"
  shows "scans_as (2 + steps) (prefix @ '' '' @ txt) (first # ts)"
  unfolding scans_as_def
proof (intro allI impI)
  fix n :: nat and b :: char and rest :: string and a :: "lexeme list" and st :: "(delim \<times> lexeme list) list"
  assume b: "b = CHR '' '' \<or> b = CHR '')'' \<or> b = CHR '';'' \<or> b = CHR '','' \<or> b = CHR '']''"
  have scanned: "lx_scan (steps + n) (txt @ b # rest) (first # a) st =
      lx_scan n (b # rest) (rev ts @ first # a) st"
    by (rule scans[OF body b])
  have fuel: "2 + steps + n = Suc (Suc (steps + n))" by simp
  show "lx_scan (2 + steps + n) ((prefix @ '' '' @ txt) @ b # rest) a st =
     lx_scan n (b # rest) (rev (first # ts) @ a) st"
    by (simp only: fuel append_assoc append_Cons append_Nil token target(1) scan_space[OF target(2)]
        scanned[unfolded target(1) append_Cons] rev.simps)
qed

private lemma scans_reference_headers:
  assumes lifetime: "reference_lifetime_valid tab l" and target: "txt = c # cs" "\<not> lx_space c"
    and body: "scans_as steps txt ts"
  shows "scans_as (reference_header_steps l m + steps)
    (reference_header_text l m @ txt) (reference_lifetime_tokens l @ reference_mut_tokens m @ ts)"
proof -
  have mut: "scans_as ((if m = Shared then 0 else 2) + steps) (mut_text m @ txt) (reference_mut_tokens m @ ts)"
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
    have prefix: "scans_as (2 + ((if m = Shared then 0 else 2) + steps))
      ((CHR 0x27 # word) @ '' '' @ mut_text m @ txt)
      (Atom NameTok (CHR 0x27 # word) # reference_mut_tokens m @ ts)"
      using scans_after_reference_prefix[OF token first mut] by (simp only: append_assoc append_Cons)
    show ?thesis using prefix unfolding Some pair
      by (simp add: reference_header_steps_def reference_header_text_def reference_lifetime_text_def
              reference_lifetime_tokens_def append_assoc)
  qed
qed

private lemma simple_type_first_token:
  assumes "printed_type_form_valid tab f"
  shows "\<exists>t rest. printed_type_form_tokens f = t # rest
     \<and> t \<noteq> ty_sym ''&'' \<and> t \<noteq> ty_sym ''&&''"
proof (cases f)
  case (ScalarTypeForm t)
  have "scalar_type t" using assms unfolding ScalarTypeForm by simp
  then show ?thesis unfolding ScalarTypeForm by (cases t; simp add: ty_sym_def)
next
  case (PathTypeForm p)
  have p: "plain_path_valid tab p" using assms unfolding PathTypeForm by (simp add: plain_type_valid_def)
  show ?thesis
  proof (cases p)
    case (PlainRelative names)
    show ?thesis using p unfolding PathTypeForm PlainRelative by (cases names; auto simp: ty_sym_def)
  next
    case (PlainAbsolute root names)
    then show ?thesis unfolding PathTypeForm by (simp add: ty_sym_def)
  qed
qed

private lemma simple_type_first_char:
  assumes "printed_type_form_valid tab f"
  shows "\<exists>c cs. printed_type_form_text f = c # cs \<and> c \<noteq> CHR ''&'' \<and> c \<noteq> CHR ''=''"
proof (cases f)
  case (ScalarTypeForm t)
  have t: "scalar_type t" using assms unfolding ScalarTypeForm by simp
  have i: "\<exists>c cs. integer_type_text ty = c # cs \<and> c \<noteq> CHR ''&'' \<and> c \<noteq> CHR ''=''" for ty
    by (cases ty; simp add: integer_type_text_def int_types_def)
  show ?thesis unfolding ScalarTypeForm using t i by (cases t; auto)
next
  case (PathTypeForm p)
  have p: "plain_path_valid tab p" using assms unfolding PathTypeForm by (simp add: plain_type_valid_def)
  show ?thesis
  proof (cases p)
    case (PlainRelative names)
    obtain x xs where names: "names = x # xs" using p unfolding PlainRelative by (cases names; auto)
    have name: "printed_identifier (fst x)" using p unfolding PlainRelative names by simp
    obtain c cs where start: "fst x = c # cs" "lx_name_start c"
    proof (cases "simple_identifier (fst x)")
      case True
      have starts: "lx_starts lx_name_start (fst x)" using True unfolding simple_identifier_def by simp
      show thesis using starts by (cases "fst x"; auto intro: that)
    next
      case False
      obtain plain where raw: "fst x = ''r#'' @ plain"
        using name False unfolding printed_identifier_def by blast
      show thesis by (rule that[of "CHR ''r''" "CHR ''#'' # plain"]; simp add: raw lx_name_start_def)
    qed
    have excludes: "\<not> lx_name_start (CHR ''&'')" "\<not> lx_name_start (CHR ''='')"
      by (simp add: lx_name_start_def)+
    have shape: "\<exists>rest. plain_type_text p = c # rest"
      using start(1) unfolding PlainRelative names by (cases xs; simp)
    show ?thesis unfolding PathTypeForm printed_type_form_text.simps
      using shape start(2) excludes by blast
  next
    case (PlainAbsolute root names)
    then show ?thesis unfolding PathTypeForm by simp
  qed
qed


lemma scan_arrow:
  "lx_scan (Suc n) (''-> '' @ rest) a st =
    lx_scan n (CHR '' '' # rest) (ty_sym ''->'' # a) st"
  by (subst lx_scan.simps; simp add: lx_space_def lx_next_def lx_name_start_def lx_digit_def lx_punctuation_def
      lx_delim_def spelling_view_def Let_def ty_sym_def del: lx_scan.simps)

private lemma scan_callable_type_parts:
  assumes args: "list_all (piece_valid_before (CHR '')'') steps render encode) xs"
    and returned: "scans_as ret_steps ret_text ret_tokens"
    and start: "\<exists>c cs. ret_text = c # cs \<and> \<not> lx_space c"
  shows "scans_as (8 + comma_list_steps steps xs + ret_steps)
     (''dyn Fn'' @ parens (comma_join (map render xs)) @ '' -> '' @ ret_text)
     ([token_name ''dyn'', token_name ''Fn'', Group Round (join_tokens (ty_sym '','') (map encode xs)),
       ty_sym ''->''] @ ret_tokens)"
  unfolding scans_as_def
proof (intro allI impI)
  fix n :: nat and c :: char and rest :: string and a :: "lexeme list" and st :: "(delim \<times> lexeme list) list"
  assume end_char: "c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '']''"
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
    by (rule scans[OF returned end_char])
  have fuel: "8 + comma_list_steps steps xs + ret_steps + n = Suc (Suc (Suc (Suc ?fuel)))" by arith
  show "lx_scan (8 + comma_list_steps steps xs + ret_steps + n)
       ((''dyn Fn'' @ parens ?body @ '' -> '' @ ret_text) @ c # rest) a st =
     lx_scan n (c # rest)
       (rev ([token_name ''dyn'', token_name ''Fn'', Group Round ?pieces, ty_sym ''->''] @ ret_tokens) @ a) st"
    using trans[OF dyn trans[OF fn trans[OF arguments trans[OF mark ret]]]]
    by (simp only: fuel parens_def enclosure_def append_assoc append_Cons append_Nil rev_append rev.simps)
qed

private lemma compound_type_lexes_with_refs:
  assumes "compound_type_valid tab f"
  shows "scans_as (compound_type_steps_with_refs k f)
    (replicate k (CHR ''&'') @ compound_type_text f) (extra_references k (compound_type_tokens f))"
  using assms
proof (induction f arbitrary: k)
  case (SimpleType x)
  then have x: "printed_type_form_valid tab x" by simp
  have bare: "scans_as (printed_type_form_steps x) (printed_type_form_text x) (printed_type_form_tokens x)"
    unfolding scans_as_def by (intro allI impI; rule scan_type_form_delimited[OF x]; blast)
  obtain c cs where first: "printed_type_form_text x = c # cs" "c \<noteq> CHR ''&''" "c \<noteq> CHR ''=''"
    using simple_type_first_char[OF x] by blast
  have start: "printed_type_form_tokens x = [] \<or>
   (\<exists>t rest. printed_type_form_tokens x = t # rest \<and> t \<noteq> ty_sym ''&'' \<and> t \<noteq> ty_sym ''&&'')"
    using simple_type_first_token[OF x] by blast
  show ?case unfolding compound_type_steps_with_refs.simps compound_type_text.simps compound_type_tokens.simps
    extra_reference_run[OF start] by (rule scans_with_ampersands[OF bare first])

next
  case (GenericType f t)
  have valid: "type_path_tree_valid tab f" using GenericType.prems by simp
  let ?tokens = "complete_type_prefix_tokens (type_path_tree_prefix f)"
  let ?text = "complete_type_prefix_text (type_path_tree_prefix f)"
  let ?steps = "complete_type_prefix_steps (type_path_tree_prefix f)"
  obtain c cs where start: "?text = c # cs" "c \<noteq> CHR ''&''" "c \<noteq> CHR ''=''"
    using type_path_tree_character_start[OF valid] by blast
  obtain first rest where tokens: "?tokens = first # rest"
    using complete_path_tree_nonempty[OF valid] by (cases ?tokens; auto)
  have no: "first \<noteq> ty_sym ''&''" "first \<noteq> ty_sym ''&&''"
    using no_separator_punct_in_path_tree[where f=f and sep="''&''"]
      no_separator_punct_in_path_tree[where f=f and sep="''&&''"] unfolding tokens by auto
  have head: "?tokens = [] \<or> (\<exists>t rest. ?tokens = t # rest \<and> t \<noteq> ty_sym ''&'' \<and> t \<noteq> ty_sym ''&&'')"
    using tokens no by blast
  show ?case unfolding compound_type_steps_with_refs.simps compound_type_text.simps compound_type_tokens.simps
    extra_reference_run[OF head] by (rule scans_with_ampersands[OF type_path_tree_scans[OF valid] start])
next
  case (TupleType ts)
  have ts: "list_all (compound_type_valid tab) ts" using TupleType.prems by simp
  have pieces: "list_all (piece_valid compound_type_steps compound_type_text compound_type_tokens) ts"
    unfolding list_all_iff
  proof (intro ballI)
    fix x assume x: "x \<in> set ts"
    have valid: "compound_type_valid tab x" using ts x unfolding list_all_iff by blast
    have delimit: "\<And>c. c = CHR '','' \<or> c = CHR '')'' \<Longrightarrow>
         c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '']''" by blast
    have lex: "lexes_piece (compound_type_steps x) (compound_type_text x) (compound_type_tokens x)"
      by (intro lexes_piece_def[THEN iffD2] allI impI; rule scans[OF TupleType.IH[OF x valid, of 0, simplified] delimit])
    show "piece_valid compound_type_steps compound_type_text compound_type_tokens x"
      using compound_type_start[OF valid] lex unfolding piece_valid_def by blast
  qed
  have bare: "scans_as (tuple_scan_steps (map compound_type_steps ts)) (compound_type_text (TupleType ts)) (compound_type_tokens (TupleType ts))"
    unfolding compound_type_text.simps compound_type_tokens.simps tuple_chunks_have_trailing_comma
    by (rule scan_tuple_value[OF pieces])
  obtain c cs where first: "compound_type_text (TupleType ts) = c # cs" "c \<noteq> CHR ''&''" "c \<noteq> CHR ''=''"
    by (cases ts; cases "tl ts"; auto simp: enclosure_def parens_def)
  have start: "compound_type_tokens (TupleType ts) = [] \<or>
     (\<exists>t rest. compound_type_tokens (TupleType ts) = t # rest \<and> t \<noteq> ty_sym ''&'' \<and> t \<noteq> ty_sym ''&&'')"
    by (simp add: ty_sym_def)
  show ?case using scans_with_ampersands[OF bare first, of k]
    by (simp only: compound_type_steps_with_refs.simps extra_reference_run[OF start])

next
  case (CallableType xs ret)
  have valid: "list_all (compound_type_valid tab) xs" and ret: "compound_type_valid tab ret" using CallableType.prems by simp_all
  have args: "list_all (piece_valid_before (CHR '')'') compound_type_steps compound_type_text compound_type_tokens) xs"
    unfolding list_all_iff
  proof (intro ballI)
    fix t assume member: "t \<in> set xs"
    have good: "compound_type_valid tab t" using valid member unfolding list_all_iff by blast
    have scanned: "scans_as (compound_type_steps t) (compound_type_text t) (compound_type_tokens t)"
      using CallableType.IH(1)[OF member good, of 0] by simp
    have lex: "lexes_piece_before (CHR '')'') (compound_type_steps t) (compound_type_text t) (compound_type_tokens t)"
      unfolding lexes_piece_before_def by (intro allI impI; rule scans[OF scanned]; blast)
    show "piece_valid_before (CHR '')'') compound_type_steps compound_type_text compound_type_tokens t"
      using lex compound_type_start[OF good] unfolding piece_valid_before_def by blast
  qed
  have ret_scan: "scans_as (compound_type_steps ret) (compound_type_text ret) (compound_type_tokens ret)"
    using CallableType.IH(2)[OF ret, of 0] by simp
  have bare: "scans_as (8 + comma_list_steps compound_type_steps xs + compound_type_steps ret)
      (compound_type_text (CallableType xs ret)) (compound_type_tokens (CallableType xs ret))"
    unfolding compound_type_text.simps compound_type_tokens.simps
    by (rule scan_callable_type_parts[OF args ret_scan compound_type_start[OF ret]])
  obtain c cs where first: "compound_type_text (CallableType xs ret) = c # cs"
    "c \<noteq> CHR ''&''" "c \<noteq> CHR ''=''" by auto
  have starts: "compound_type_tokens (CallableType xs ret) = [] \<or>
     (\<exists>t rest. compound_type_tokens (CallableType xs ret) = t # rest \<and> t \<noteq> ty_sym ''&'' \<and> t \<noteq> ty_sym ''&&'')"
    by (simp add: ty_sym_def token_name_def)
  show ?case using scans_with_ampersands[OF bare first, of k]
    by (simp only: compound_type_steps_with_refs.simps tuple_count_map extra_reference_run[OF starts])

next
  case (SliceType x)
  have valid: "compound_type_valid tab x" using SliceType.prems by simp
  let ?f = "compound_type_steps x"
  let ?txt = "compound_type_text x"
  let ?ts = "compound_type_tokens x"
  have square: "CHR '']'' = CHR '' '' \<or> CHR '']'' = CHR '')'' \<or>
      CHR '']'' = CHR '';'' \<or> CHR '']'' = CHR '','' \<or> CHR '']'' = CHR '']''" by simp
  have bare: "scans_as (?f + 2) (compound_type_text (SliceType x)) (compound_type_tokens (SliceType x))"
    unfolding compound_type_text.simps compound_type_tokens.simps scans_as_def
  proof (intro allI impI)
    fix n :: nat and c :: char and s :: string and a :: "lexeme list" and st :: "(delim \<times> lexeme list) list"
    assume "c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '']''"
    let ?rest = "c # s"
    let ?frame = "(Square,a) # st"
    have body: "lx_scan (?f + Suc n) (?txt @ CHR '']'' # ?rest) [] ?frame =
        lx_scan (Suc n) (CHR '']'' # ?rest) (rev ?ts) ?frame"
      using scans[OF SliceType.IH[OF valid, of 0, simplified] square, of "Suc n" ?rest "[]" ?frame] by (simp only: append_Nil2)
    have fuel: "?f + 2 + n = Suc (?f + Suc n)" by simp
    show "lx_scan (?f + 2 + n) (enclosure ''['' '']'' ?txt @ ?rest) a st =
          lx_scan n ?rest (rev [Group Square ?ts] @ a) st"
      by (simp only: fuel enclosure_def append_assoc append_Cons append_Nil scan_open_square body
           scan_close_square rev_rev_ident rev.simps)
  qed
  obtain c cs where first: "compound_type_text (SliceType x) = c # cs" "c \<noteq> CHR ''&''" "c \<noteq> CHR ''=''"
    by (auto simp: enclosure_def)
  have start: "compound_type_tokens (SliceType x) = [] \<or>
     (\<exists>t rest. compound_type_tokens (SliceType x) = t # rest \<and> t \<noteq> ty_sym ''&'' \<and> t \<noteq> ty_sym ''&&'')"
    by (simp add: ty_sym_def)
  show ?case using scans_with_ampersands[OF bare first, of k]
    by (simp only: compound_type_steps_with_refs.simps extra_reference_run[OF start])
next
  case (ArrayType x len)
  have valid: "compound_type_valid tab x" using ArrayType.prems by simp
  let ?f = "compound_type_steps x"
  let ?txt = "compound_type_text x"
  let ?ts = "compound_type_tokens x"
  let ?num = "decimal_text len"
  let ?semi = "ty_sym '';''"
  let ?lit = "Atom LiteralTok ?num"
  have sp: "CHR '';'' = CHR '' '' \<or> CHR '';'' = CHR '')'' \<or>
      CHR '';'' = CHR '';'' \<or> CHR '';'' = CHR '','' \<or> CHR '';'' = CHR '']''" by simp
  have sq: "CHR '']'' = CHR '' '' \<or> CHR '']'' = CHR '')'' \<or>
      CHR '']'' = CHR '';'' \<or> CHR '']'' = CHR '','' \<or> CHR '']'' = CHR '']''" by simp
  obtain y ys where digit: "?num = y # ys" "lx_digit y" using decimal_starts_digit[of len] by blast
  have char: "\<not> lx_space y" using digit(2) by (auto simp: lx_digit_def lx_space_def)
  have bare: "scans_as (?f + 5) (compound_type_text (ArrayType x len)) (compound_type_tokens (ArrayType x len))"
    unfolding compound_type_text.simps compound_type_tokens.simps scans_as_def
  proof (intro allI impI)
    fix n :: nat and c :: char and s :: string and a :: "lexeme list" and st :: "(delim \<times> lexeme list) list"
    assume "c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '']''"
    let ?rest = "c # s"
    let ?finish = "CHR '']'' # ?rest"
    let ?after_semi = "CHR '' '' # ?num @ ?finish"
    let ?frame = "(Square,a) # st"
    let ?n = "Suc (Suc (Suc (Suc n)))"
    have body: "lx_scan (?f + ?n) (?txt @ CHR '';'' # ?after_semi) [] ?frame =
       lx_scan ?n (CHR '';'' # ?after_semi) (rev ?ts) ?frame"
      using scans[OF ArrayType.IH[OF valid, of 0, simplified] sp, of ?n ?after_semi "[]" ?frame]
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
  obtain c cs where first: "compound_type_text (ArrayType x len) = c # cs" "c \<noteq> CHR ''&''" "c \<noteq> CHR ''=''"
    by (auto simp: enclosure_def)
  have start: "compound_type_tokens (ArrayType x len) = [] \<or>
     (\<exists>t rest. compound_type_tokens (ArrayType x len) = t # rest \<and> t \<noteq> ty_sym ''&'' \<and> t \<noteq> ty_sym ''&&'')"
    by (simp add: ty_sym_def)
  show ?case using scans_with_ampersands[OF bare first, of k]
    by (simp only: compound_type_steps_with_refs.simps extra_reference_run[OF start])
next
  case (ReferenceType l m t)
  have lifetime: "reference_lifetime_valid tab l" and child: "compound_type_valid tab t" using ReferenceType.prems by simp_all
  have stretch: "replicate k (CHR ''&'') @ CHR ''&'' # suffix_text = replicate (Suc k) (CHR ''&'') @ suffix_text" for suffix_text
  proof -
    have "replicate (Suc k) (CHR ''&'') = replicate k (CHR ''&'') @ ''&''"
      by (simp only: replicate_Suc replicate_append_same)
    then show ?thesis by (simp only: append_assoc append_Cons append_Nil)
  qed
  show ?case
  proof (cases "l = None \<and> m = Shared")
    case True
    then have l: "l = None" and m: "m = Shared" by simp_all
    show ?thesis using ReferenceType.IH[OF child, of "Suc k"]
      by (simp add: l m reference_header_text_def reference_lifetime_text_def reference_type_tokens_def
          reference_lifetime_tokens_def extra_references_push stretch)
  next
    case False
    let ?txt = "reference_header_text l m @ compound_type_text t"
    let ?ts = "reference_lifetime_tokens l @ reference_mut_tokens m @ compound_type_tokens t"
    obtain c cs where t: "compound_type_text t = c # cs" "\<not> lx_space c"
      using compound_type_start[OF child] by blast
    have body: "scans_as (compound_type_steps t) (compound_type_text t) (compound_type_tokens t)"
      using ReferenceType.IH[OF child, of 0] by simp
    have header: "scans_as (reference_header_steps l m + compound_type_steps t) ?txt ?ts"
      by (rule scans_reference_headers[OF lifetime t body])
    obtain a more where first: "?txt = a # more" "a \<noteq> CHR ''&''" "a \<noteq> CHR ''=''"
      using False by (cases l; cases m; auto simp: reference_header_text_def reference_lifetime_text_def split: prod.splits)
    have start: "?ts = [] \<or> (\<exists>a more. ?ts = a # more \<and> a \<noteq> ty_sym ''&'' \<and> a \<noteq> ty_sym ''&&'')"
      using explicit_reference_start[of l m "compound_type_tokens t"] False by (cases m; auto)
    show ?thesis using scans_with_ampersands[OF header first, of "Suc k"]
      by (simp add: False reference_type_tokens_def extra_references_push extra_reference_run[OF start]
          stretch append_assoc)
  qed
qed

lemma compound_type_lexes:
  assumes "compound_type_valid tab f"
  shows "scans_as (compound_type_steps f) (compound_type_text f) (compound_type_tokens f)"
  using compound_type_lexes_with_refs[OF assms, of 0] by simp

private lemma reference_ampersands_length:
  "length (reference_ampersands k) \<le> k"
  by (induction k rule: reference_ampersands.induct; simp)

private lemma compound_type_text_fuel_with_refs:
  assumes "compound_type_valid tab t"
  shows "compound_type_steps_with_refs k t \<le> k + length (compound_type_text t)"
  using assms
proof (induction t arbitrary: k)
  case (SimpleType x)
  then have x: "printed_type_form_valid tab x" by simp
  show ?case using type_form_fuel[OF x] reference_ampersands_length[of k]
    by (simp; arith)
next
  case (GenericType f t)
  have valid: "type_path_tree_valid tab f" using GenericType.prems by simp
  show ?case using complete_type_path_tree_width[OF valid] reference_ampersands_length[of k]
    by (simp; arith)
next
  case (TupleType xs)
  have valid: "list_all (compound_type_valid tab) xs" using TupleType.prems by simp
  have bounds: "list_all (\<lambda>t. compound_type_steps t \<le> length (compound_type_text t)) xs"
    unfolding list_all_iff
  proof (intro ballI)
    fix t assume member: "t \<in> set xs"
    then have t: "compound_type_valid tab t" using valid unfolding list_all_iff by blast
    show "compound_type_steps t \<le> length (compound_type_text t)" using TupleType.IH[OF member t, of 0] by simp
  qed
  have body: "tuple_scan_steps (map compound_type_steps xs) \<le> length (compound_type_text (TupleType xs))"
  proof (cases "length xs = 1")
    case True
    then obtain t where xs: "xs = [t]" by (cases xs; auto)
    show ?thesis unfolding xs using bounds[unfolded xs]
      by (simp add: tuple_scan_steps_def parens_def enclosure_def)
  next
    case False
    have tuple_rendered: "tuple_text (map compound_type_text xs) = parens (comma_join (map compound_type_text xs))"
      using False by (cases xs; cases "tl xs"; simp)
    have budget: "comma_list_steps compound_type_steps xs \<le> length (comma_join (map compound_type_text xs))"
      by (rule comma_list_fuel[where steps=compound_type_steps and representation=compound_type_text, OF bounds])
    show ?thesis using False budget
      unfolding compound_type_text.simps tuple_rendered tuple_scan_steps_def tuple_count_map length_map
      by (simp add: parens_def enclosure_def)
  qed
  show ?case using body reference_ampersands_length[of k] by (simp; arith)
next
  case (CallableType xs ret)
  have valid: "list_all (compound_type_valid tab) xs" and ret: "compound_type_valid tab ret" using CallableType.prems by simp_all
  have bounds: "list_all (\<lambda>t. compound_type_steps t \<le> length (compound_type_text t)) xs"
  proof (unfold list_all_iff, intro ballI)
    fix t assume member: "t \<in> set xs"
    have good: "compound_type_valid tab t" using valid member unfolding list_all_iff by blast
    show "compound_type_steps t \<le> length (compound_type_text t)" using CallableType.IH(1)[OF member good, of 0] by simp
  qed
  have args: "comma_list_steps compound_type_steps xs \<le> length (comma_join (map compound_type_text xs))"
    by (rule comma_list_fuel[OF bounds])
  have rest: "compound_type_steps ret \<le> length (compound_type_text ret)" using CallableType.IH(2)[OF ret, of 0] by simp
  show ?case using args rest reference_ampersands_length[of k]
    by (simp add: tuple_count_map parens_def enclosure_def; arith)
next
  case (SliceType t)
  have "compound_type_steps t \<le> length (compound_type_text t)" using SliceType.IH[of 0] SliceType.prems by simp
  then show ?case using reference_ampersands_length[of k] by (simp add: enclosure_def; arith)
next
  case (ArrayType t n)
  obtain c cs where size: "decimal_text n = c # cs" using decimal_starts_digit[of n] by blast
  have valid: "compound_type_valid tab t" using ArrayType.prems by simp
  have smaller: "compound_type_steps t \<le> length (compound_type_text t)"
    using ArrayType.IH[OF valid, of 0] by simp
  show ?case using smaller reference_ampersands_length[of k] unfolding compound_type_steps_with_refs.simps compound_type_text.simps size
    by (simp add: enclosure_def; arith)
next
  case (ReferenceType l m t)
  have child: "compound_type_valid tab t" using ReferenceType.prems by simp
  show ?case
  proof (cases "l = None \<and> m = Shared")
    case True
    then have bare: "l = None" "m = Shared" by simp_all
    show ?thesis using ReferenceType.IH[OF child, of "Suc k"]
      by (simp add: bare reference_header_text_def reference_lifetime_text_def)
  next
    case False
    have prefix: "reference_header_steps l m \<le> length (reference_header_text l m)"
      by (cases l; cases m; simp add: reference_header_steps_def reference_header_text_def
              reference_lifetime_text_def split: prod.splits)
    have inner: "compound_type_steps t \<le> length (compound_type_text t)" using ReferenceType.IH[OF child, of 0] by simp
    show ?thesis using False prefix inner reference_ampersands_length[of "Suc k"] by (simp; arith)
  qed
qed

lemma compound_type_text_fuel:
  assumes "compound_type_valid tab t"
  shows "compound_type_steps t \<le> length (compound_type_text t)"
  using compound_type_text_fuel_with_refs[OF assms, of 0] by simp

fun source_compound_type where
  "source_compound_type (TyTuple ts) = (ts \<noteq> [] \<and> list_all source_compound_type ts)"
| "source_compound_type (TyDynFn args ret) = (list_all source_compound_type args \<and> source_compound_type ret)"
| "source_compound_type (TySlice t) = source_compound_type t"
| "source_compound_type (TyArray t n) = source_compound_type t"
| "source_compound_type (TyRef l m t) = source_compound_type t"
| "source_compound_type t = (simple_source_type t \<or> source_type_path_tree t)"

private fun delimited_type_node where
  "delimited_type_node (TyTuple ts) = True"
| "delimited_type_node (TySlice t) = True"
| "delimited_type_node (TyArray t n) = True"
| "delimited_type_node _ = False"

private lemma delimited_type_node_excludes_simple [simp]:
  "delimited_type_node t \<Longrightarrow> \<not> simple_source_type t"
  by (cases t; simp_all add: simple_source_type_def)

private lemma source_type_selects_delimited:
  "source_compound_type t \<Longrightarrow> \<not> simple_source_type t \<Longrightarrow> \<not> source_type_path_tree t \<Longrightarrow>
   delimited_type_node t \<or> (\<exists>l m child. t = TyRef l m child) \<or> (\<exists>args ret. t = TyDynFn args ret)"
  by (cases t; simp_all)

private lemma prepend_reference_adds_no_names:
  "concat (map token_names (prepend_reference ts)) = concat (map token_names ts)"
proof (induction ts)
  case Nil
  then show ?case by (simp add: ty_sym_def)
next
  case (Cons t ts)
  show ?case
  proof (cases t)
    case (Atom kind s)
    then show ?thesis using Cons.IH by (cases kind; simp add: ty_sym_def)
  next
    case (Group d body)
    then show ?thesis by (simp add: ty_sym_def)
  qed
qed


private lemma joined_type_names_known:
  "list_all (printed_token_names_known tab) chunks \<Longrightarrow>
    printed_token_names_known tab (join_tokens (ty_sym '','') chunks)"
  by (induction chunks; simp add: printed_token_names_known_def ty_sym_def list_all_append)

lemma compound_type_names_known:
  assumes "compound_type_valid tab f"
  shows "printed_token_names_known tab (compound_type_tokens f)"
  using assms
proof (induction f)
  case (SimpleType t)
  show ?case
  proof (cases t)
    case (ScalarTypeForm ty)
    then show ?thesis using SimpleType by (simp add: printed_token_names_known_def scalar_type_names_def)
  next
    case (PathTypeForm path)
    have "plain_path_valid tab path" using SimpleType.prems unfolding PathTypeForm
      by (simp add: plain_type_valid_def)
    then show ?thesis unfolding compound_type_tokens.simps PathTypeForm printed_type_form_tokens.simps
      by (rule plain_path_tokens_known)
  qed
next
  case (GenericType f t)
  then show ?case by (simp add: complete_type_path_tree_names)
next
  case (TupleType ts)
  have children: "\<And>t. t \<in> set ts \<Longrightarrow> printed_token_names_known tab (compound_type_tokens t)"
    using TupleType.prems TupleType.IH by (simp add: list_all_iff)
  have parts: "list_all (printed_token_names_known tab) (type_tuple_chunks (map compound_type_tokens ts))"
    using children unfolding type_tuple_chunks_def printed_token_names_known_def
    by (auto simp: list_all_iff)
  from joined_type_names_known[OF parts] show ?case by (simp add: printed_token_names_known_def)
next
  case (CallableType xs ret)
  have args: "list_all (printed_token_names_known tab) (map compound_type_tokens xs)"
    using CallableType.prems CallableType.IH(1) by (simp add: list_all_iff)
  have ret: "printed_token_names_known tab (compound_type_tokens ret)" using CallableType by simp
  show ?case using joined_type_names_known[OF args] ret CallableType.prems
    by (simp add: printed_token_names_known_def ty_sym_def token_name_def list_all_append)
next
  case (SliceType t)
  then show ?case by (simp add: printed_token_names_known_def)
next
  case (ArrayType t n)
  then show ?case by (simp add: printed_token_names_known_def list_all_append ty_sym_def)
next
  case (ReferenceType l m t)
  have child: "compound_type_valid tab t" and lifetime: "reference_lifetime_valid tab l" using ReferenceType.prems by simp_all
  have known: "printed_token_names_known tab (reference_lifetime_tokens l)"
    using lifetime unfolding reference_lifetime_tokens_def reference_lifetime_valid_def
    by (cases l; simp add: printed_token_names_known_def split: prod.splits)
  have mut: "printed_token_names_known tab (reference_mut_tokens m)"
    using ReferenceType.prems by (cases m; simp add: printed_token_names_known_def)
  show ?case using ReferenceType.IH[OF child] known mut
    unfolding compound_type_tokens.simps reference_type_tokens_def printed_token_names_known_def
    by (simp add: prepend_reference_adds_no_names list_all_append)
qed

private lemma path_type_not_delimited [simp]:
  "\<not> delimited_type_node (path_type tab p ts)"
  unfolding path_type_def named_type_def qualified_type_def Let_def
  by (auto split: list.splits option.splits if_splits)

private lemma non_group_type_not_delimited:
  assumes read: "read_type (Suc k) tab (Atom tag s # tail) = Some (t,rest)"
  shows "\<not> delimited_type_node t"
proof -
  have paths: "qualified_path_type_reader k tab (Atom tag s # tail) = Some (t,rest)
         \<Longrightarrow> \<not> delimited_type_node t"
    by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some split: prod.splits option.splits)
  show ?thesis using read
    apply (subst (asm) read_type.simps(2))
    by (cases tag; auto simp: Let_def Option.bind_eq_Some_conv map_option_eq_Some apfst_def split:
          if_splits list.splits option.splits prod.splits lexeme.splits lex_kind.splits delim.splits)
qed

private lemma group_source_type_tokens:
  "source_token_valid tab (Group d body) \<Longrightarrow> list_all (source_token_valid tab) body"
  by (simp add: source_token_valid_def list_all_iff)

private lemma source_type_semicolon_parts:
  assumes source: "list_all (source_token_valid tab) body"
  shows "list_all (list_all (source_token_valid tab)) (ty_parts (ty_sym '';'') body)"
  unfolding ty_parts_def by (rule ty_split_keeps_tokens[OF source]; simp)

private lemma round_type_result:
  assumes "read_type (Suc k) tab (Group Round args # tail) = Some (t,rest)"
  obtains ts where "ty_map_options (whole (read_type k tab)) (ty_csv args) = Some ts" "rest = tail"
    "(case ts of [] \<Rightarrow> TyUnit | [child] \<Rightarrow> if ty_parts (ty_sym '','') args = [args] then child else TyTuple [child]
      | _ \<Rightarrow> TyTuple ts) = t"
  using assms
  apply (subst (asm) read_type.simps(2))
  by (simp only: list.case lexeme.case delim.case; auto simp: map_option_eq_Some)

private lemma square_type_result:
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

private lemma identifier_does_not_start_with_apostrophe:
  "printed_identifier s \<Longrightarrow> hd s \<noteq> CHR 0x27"
  unfolding printed_identifier_def simple_identifier_def
  by (cases s; auto simp: lx_name_start_def)

private lemma read_source_lifetime:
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

private lemma source_after_type_mut:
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

private lemma read_source_reference_head:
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

private lemma path_type_not_reference [simp]:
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

private lemma read_source_atomic_reference:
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


private lemma path_type_is_not_callable [simp]:
  "path_type tab path args \<noteq> TyDynFn xs ret"
  by (auto simp: path_type_def named_type_def qualified_type_def Let_def
      split: list.splits option.splits if_splits)

private lemma source_callable_type_name:
  assumes "read_type (Suc n) tab (Atom k name # tokens) = Some (TyDynFn xs ret,rest)"
  shows "Atom k name = token_name ''dyn''"
  using assms apply (subst (asm) read_type.simps(2))
  by (cases k; auto simp: Let_def token_name_def map_option_eq_Some Option.bind_eq_Some_conv
    split: if_splits list.splits lexeme.splits prod.splits option.splits delim.splits
    del: read_type.simps)

private lemma read_source_callable_type:
  assumes "read_type (Suc n) tab (token_name ''dyn'' # tokens) = Some (TyDynFn args ret,rest)"
  obtains inner following where
    "tokens = token_name ''Fn'' # Group Round inner # following"
    "ty_map_options (whole (read_type n tab)) (ty_csv inner) = Some args"
    "(if ty_starts (ty_sym ''->'') following then read_type n tab (tl following) else Some (TyUnit,following)) = Some (ret,rest)"
  using assms
  by (subst (asm) read_type.simps(2); auto simp: token_name_def Option.bind_eq_Some_conv map_option_eq_Some
        split: list.splits option.splits prod.splits lexeme.splits lex_kind.splits delim.splits if_splits
        del: read_type.simps)


lemma read_source_compound_type:
  assumes read: "read_type n tab tokens = Some (t,rest)"
    and good: "list_all (source_token_valid tab) tokens"
    and output_ok: "source_compound_type t"
  shows "\<exists>f. compound_type_valid tab f \<and> compound_type_ast f = t \<and> list_all (source_token_valid tab) rest"
  using assms
proof (induction n arbitrary: tokens t rest)
  case 0
  then show ?case by simp
next
  case (Suc n)
  show ?case
  proof (cases "simple_source_type t")
    case True
    obtain f where f: "printed_type_form_valid tab f" "printed_type_form_ast f = t"
      "list_all (source_token_valid tab) rest"
      using read_source_type_form[OF Suc.prems(1,2) True] by blast
    show ?thesis using f by (intro exI[of _ "SimpleType f"]; simp)
  next
    case False
    note compound = False
    show ?thesis
    proof (cases "source_type_path_tree t")
      case True
      obtain path where path: "type_path_tree_valid tab path" "type_path_tree_ast tab path = t"
        "list_all (source_token_valid tab) rest"
        using read_source_generic_path_tree[OF Suc.prems(1,2) True] by blast
      show ?thesis using path by (intro exI[of _ "GenericType path t"]; simp)
    next
      case False
      have target: "delimited_type_node t \<or> (\<exists>l m child. t = TyRef l m child) \<or> (\<exists>args ret. t = TyDynFn args ret)"
        by (rule source_type_selects_delimited[OF Suc.prems(3) compound False])
      have front: "(\<exists>d args tail. tokens = Group d args # tail \<and> (d = Round \<or> d = Square)) \<or> ?thesis"
      proof -
        from lexeme_list_front[of tokens] show ?thesis
        proof (elim disjE exE)
          assume "tokens = []"
          with Suc.prems(1) show ?thesis by simp
        next
          fix kind word tail
          assume tokens: "tokens = Atom kind word # tail"
          have trans: "\<not> delimited_type_node t" by (rule non_group_type_not_delimited[OF Suc.prems(1)[unfolded tokens]])
          from target trans consider
            (Reference) l m child where "t = TyRef l m child"
          | (Callable) args ret where "t = TyDynFn args ret" by blast
          then show ?thesis
          proof cases
            case (Reference l m child)
            note t = Reference
            have valid: "list_all (source_token_valid tab) (Atom kind word # tail)" using Suc.prems(2) unfolding tokens .
            obtain lt more where lifetime: "reference_lifetime_valid tab lt" "l = map_option snd lt"
                and parsed: "read_type n tab more = Some (child,rest)" "list_all (source_token_valid tab) more"
                and mut: "m = Mut \<longrightarrow> symbol tab ''mut'' \<noteq> None"
              by (rule read_source_atomic_reference[OF Suc.prems(1)[unfolded tokens t] valid])
            have inner: "source_compound_type child" using Suc.prems(3) unfolding t by simp
            obtain f where f: "compound_type_valid tab f" "compound_type_ast f = child"
              and rest: "list_all (source_token_valid tab) rest" using Suc.IH[OF parsed inner] by blast
            have "compound_type_valid tab (ReferenceType lt m f) \<and> compound_type_ast (ReferenceType lt m f) = t \<and>
               list_all (source_token_valid tab) rest"
              using f lifetime mut rest unfolding t by simp
            then show ?thesis by blast
          next
            case (Callable args ret)
            have word: "Atom kind word = token_name ''dyn''"
              by (rule source_callable_type_name[OF Suc.prems(1)[unfolded tokens Callable]])
            obtain inside following where header: "tail = token_name ''Fn'' # Group Round inside # following"
              and args: "ty_map_options (whole (read_type n tab)) (ty_csv inside) = Some args"
              and result: "(if ty_starts (ty_sym ''->'') following then read_type n tab (tl following)
                    else Some (TyUnit,following)) = Some (ret,rest)"
              by (rule read_source_callable_type[OF Suc.prems(1)[unfolded tokens Callable word]])
            have inside: "list_all (source_token_valid tab) inside" and following: "list_all (source_token_valid tab) following"
              using Suc.prems(2) unfolding tokens word header by (simp_all add: source_token_valid_def list_all_iff)
            have markers: "symbol tab ''dyn'' \<noteq> None" "symbol tab ''Fn'' \<noteq> None"
              using Suc.prems(2) unfolding tokens word header
              by (simp_all add: source_token_valid_def token_name_def)
            have supported: "list_all source_compound_type args" "source_compound_type ret"
              using Suc.prems(3) unfolding Callable by simp_all
            obtain forms where forms: "list_all (compound_type_valid tab) forms" "map compound_type_ast forms = args"
            proof -
              have "\<exists>forms. list_all (compound_type_valid tab) forms \<and> map compound_type_ast forms = args"
              proof (rule shaped_reader_list_images[OF args ty_csv_keeps_tokens[OF inside] supported(1)])
                fix ts u
                assume ts: "list_all (source_token_valid tab) ts" and u: "source_compound_type u"
                  and read: "whole (read_type n tab) ts = Some u"
                have "read_type n tab ts = Some (u,[])"
                  using read unfolding whole_def by (auto split: option.splits prod.splits list.splits)
                from Suc.IH[OF this ts u] show "\<exists>f. compound_type_valid tab f \<and> compound_type_ast f = u" by blast
              qed
              then show thesis using that by blast
            qed
            obtain rf where rf: "compound_type_valid tab rf" "compound_type_ast rf = ret"
              "list_all (source_token_valid tab) rest"
            proof (cases "ty_starts (ty_sym ''->'') following")
              case True
              have parsed: "read_type n tab (tl following) = Some (ret,rest)" using result True by simp
              have source: "list_all (source_token_valid tab) (tl following)" using following by (cases following; simp)
              from Suc.IH[OF parsed source supported(2)] show thesis using that by blast
            next
              case False
              have ret: "ret = TyUnit" "rest = following" using False result by simp_all
              show thesis by (rule that[of "SimpleType (ScalarTypeForm TyUnit)"];
                simp add: ret following scalar_type_names_def)
            qed
            have witness: "compound_type_valid tab (CallableType forms rf) \<and> compound_type_ast (CallableType forms rf) = t \<and>
                list_all (source_token_valid tab) rest"
              using forms rf markers unfolding Callable by simp
            from witness show ?thesis by blast
          qed
        next
          fix d args tail
          assume tokens: "tokens = Group d args # tail"
          have shape: "d = Round \<or> d = Square"
          proof (cases d)
            case Curly
            then show ?thesis using Suc.prems(1) unfolding tokens by simp
          qed simp_all
          with tokens show ?thesis by blast
        qed
      qed
      from front show ?thesis
      proof
        assume group: "\<exists>d args tail. tokens = Group d args # tail \<and> (d = Round \<or> d = Square)"
        then obtain d args tail where tokens: "tokens = Group d args # tail" "d = Round \<or> d = Square" by blast
        have head_valid: "source_token_valid tab (Group d args)" and tail: "list_all (source_token_valid tab) tail"
          using Suc.prems(2) unfolding tokens(1) by simp_all
        have input: "list_all (source_token_valid tab) args" by (rule group_source_type_tokens[OF head_valid])
        from tokens(2) show ?thesis
        proof
          assume d: "d = Round"
          obtain ts where ts: "ty_map_options (whole (read_type n tab)) (ty_csv args) = Some ts" "rest = tail"
            and eq: "(case ts of [] \<Rightarrow> TyUnit | [child] \<Rightarrow> if ty_parts (ty_sym '','') args = [args] then child else TyTuple [child]
          | _ \<Rightarrow> TyTuple ts) = t"
            by (rule round_type_result[OF Suc.prems(1)[unfolded tokens(1) d]])
          have cases: "ts = [t] \<or> (t = TyTuple ts \<and> ts \<noteq> [])"
            using compound eq by (cases ts; auto simp: simple_source_type_def split: list.splits if_splits)
          have empty_options: "ty_map_options reader chunks = Some [] \<Longrightarrow> chunks = []" for reader chunks
            by (cases chunks; auto simp: map_option_eq_Some split: option.splits)
          from cases show ?thesis
          proof
            assume shape: "ts = [t]"
            obtain chunk where parsed: "whole (read_type n tab) chunk = Some t" and csv: "ty_csv args = [chunk]"
              using ts(1) unfolding shape
              by (cases "ty_csv args"; auto simp: map_option_eq_Some dest: empty_options split: list.splits option.splits)
            have chunk: "list_all (source_token_valid tab) chunk"
              using ty_csv_keeps_tokens[OF input] unfolding csv by simp
            have ast: "read_type n tab chunk = Some (t,[])"
              using parsed unfolding whole_def by (auto split: option.splits prod.splits if_splits list.splits)
            show ?thesis using Suc.IH[OF ast chunk Suc.prems(3)] tail unfolding ts(2) by simp
          next
            assume shape: "t = TyTuple ts \<and> ts \<noteq> []"
            have type: "t = TyTuple ts" and nonempty: "ts \<noteq> []" using shape by simp_all
            have all: "list_all source_compound_type ts" using Suc.prems(3) unfolding type by simp
            obtain forms where valid: "list_all (compound_type_valid tab) forms" and children: "map compound_type_ast forms = ts"
            proof -
              have "\<exists>forms. list_all (compound_type_valid tab) forms \<and> map compound_type_ast forms = ts"
              proof (rule shaped_reader_list_images[OF ts(1) ty_csv_keeps_tokens[OF input] all])
                fix ys u
                assume tokens: "list_all (source_token_valid tab) ys" and output_ok: "source_compound_type u"
                  and read: "whole (read_type n tab) ys = Some u"
                have ast: "read_type n tab ys = Some (u,[])"
                  using read unfolding whole_def by (auto split: option.splits prod.splits if_splits list.splits)
                show "\<exists>f. compound_type_valid tab f \<and> compound_type_ast f = u"
                  using Suc.IH[OF ast tokens output_ok] by simp
              qed
              then show thesis using that by blast
            qed
            have forms: "forms \<noteq> []" using children nonempty by auto
            show ?thesis using valid forms children tail unfolding ts(2) type
              by (intro exI[of _ "TupleType forms"]; simp)
          qed
        next
          assume d: "d = Square"
          from Suc.prems(1)[unfolded tokens(1) d] show ?thesis
          proof (rule square_type_result)
            fix part child
            assume parts: "ty_parts (ty_sym '';'') args = [part]"
              and parse: "whole (read_type n tab) part = Some child" and type: "t = TySlice child" and rest: "rest = tail"
            have source: "list_all (source_token_valid tab) part"
              using source_type_semicolon_parts[OF input] unfolding parts by simp
            have ast: "read_type n tab part = Some (child,[])"
              using parse unfolding whole_def by (auto split: option.splits prod.splits if_splits list.splits)
            have good: "source_compound_type child" using Suc.prems(3) unfolding type by simp
            obtain f where f: "compound_type_valid tab f" "compound_type_ast f = child"
              using Suc.IH[OF ast source good] by blast
            show ?thesis using f tail unfolding type rest by (intro exI[of _ "SliceType f"]; simp)
          next
            fix part child count
            assume parts: "\<exists>word. ty_parts (ty_sym '';'') args = [part,[Atom LiteralTok word]]"
              and parse: "whole (read_type n tab) part = Some child" and type: "t = TyArray child count" and rest: "rest = tail"
            obtain word where parts: "ty_parts (ty_sym '';'') args = [part,[Atom LiteralTok word]]" using parts by blast
            have source: "list_all (source_token_valid tab) part"
              using source_type_semicolon_parts[OF input] unfolding parts by simp
            have ast: "read_type n tab part = Some (child,[])"
              using parse unfolding whole_def by (auto split: option.splits prod.splits if_splits list.splits)
            have good: "source_compound_type child" using Suc.prems(3) unfolding type by simp
            obtain f where f: "compound_type_valid tab f" "compound_type_ast f = child"
              using Suc.IH[OF ast source good] by blast
            show ?thesis using f tail unfolding type rest by (intro exI[of _ "ArrayType f count"]; simp)
          qed
        qed
      next
        assume ?thesis
        then show ?thesis .
      qed
    qed
  qed
qed


end

end
