theory Roundtrip_Fields
  imports Roundtrip_Functions
begin

context begin

lemma read_visibility_before_type_form:
  assumes valid: "printed_type_form_valid tab t"
  shows "read_vis (visibility_tokens v @ printed_type_form_tokens t) =
     Some (v,printed_type_form_tokens t)"
proof (cases t)
  case (ScalarTypeForm ty)
  have scalar: "scalar_type ty" using valid unfolding ScalarTypeForm by simp
  have integer: "integer_type_text i \<noteq> ''pub''" "''pub'' \<noteq> integer_type_text i" for i
    by (cases i; simp add: integer_type_text_def int_types_def)+
  show ?thesis unfolding ScalarTypeForm printed_type_form_tokens.simps
    using scalar by (cases v; cases ty; simp add: token_name_def read_vis_def integer)
next
  case (PathTypeForm p)
  have path: "plain_path_valid tab p" using valid unfolding PathTypeForm
    by (simp add: plain_type_valid_def)
  show ?thesis
  proof (cases p)
    case (PlainAbsolute root ns)
    show ?thesis unfolding PathTypeForm PlainAbsolute
      by (cases v; simp add: token_name_def read_vis_def ty_sym_def)
  next
    case (PlainRelative ns)
    obtain s i rest where names: "ns = (s,i) # rest" and s: "ty_ident s"
      using path unfolding PlainRelative by (cases ns; auto simp: written_path_names_def split: prod.splits)
    then have name: "s \<noteq> ''pub''" by (simp add: ty_ident_def)
    show ?thesis unfolding PathTypeForm PlainRelative names
      by (simp only: printed_type_form_tokens.simps plain_type_tokens.simps written_path_tokens.simps
            fst_conv read_visibility[OF name])
  qed
qed

private lemma read_visibility_before_compound_type:
  assumes "compound_type_valid tab t"
  shows "read_vis (visibility_tokens v @ compound_type_tokens t) = Some (v,compound_type_tokens t)"
proof (cases t)
  case (SimpleType x)
  have valid: "printed_type_form_valid tab x" using assms unfolding SimpleType by simp
  show ?thesis unfolding SimpleType compound_type_tokens.simps
    by (rule read_visibility_before_type_form[OF valid])
next
  case (GenericType path t)
  have valid: "type_path_tree_valid tab path" using assms unfolding GenericType by simp
  obtain first rest where tokens: "complete_type_prefix_tokens (type_path_tree_prefix path) = first # rest"
    and head: "first = ty_sym ''::'' \<or> (\<exists>s. first = Atom NameTok s \<and> ty_ident s)"
    by (rule type_path_tree_token_front[OF valid])
  from head have visibility: "read_vis (visibility_tokens v @ first # rest) = Some (v,first # rest)"
  proof (elim disjE exE conjE)
    assume "first = ty_sym ''::''"
    then show ?thesis by (cases v; simp add: token_name_def read_vis_def ty_sym_def)
  next
    fix s
    assume first: "first = Atom NameTok s" and ident: "ty_ident s"
    have "s \<noteq> ''pub''" using ident by (simp add: ty_ident_def)
    then show ?thesis unfolding first by (rule read_visibility)
  qed
  show ?thesis unfolding GenericType compound_type_tokens.simps tokens by (rule visibility)
next
  case (CallableType args ret)
  show ?thesis unfolding CallableType by (cases v; simp add: read_vis_def token_name_def)
next
  case (TupleType ts)
  let ?chunks = "type_tuple_chunks (map compound_type_tokens ts)"
  let ?args = "join_tokens (ty_sym '','') ?chunks"
  have nonempty: "ts \<noteq> []" using assms unfolding TupleType by simp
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
  show ?thesis unfolding TupleType compound_type_tokens.simps
    using separate by (cases v; simp add: read_vis_def token_name_def)
next
  case (SliceType x)
  show ?thesis unfolding SliceType by (cases v; simp add: read_vis_def token_name_def)
next
  case (ArrayType x count)
  show ?thesis unfolding ArrayType by (cases v; simp add: read_vis_def token_name_def)
next
  case (ReferenceType lifetime mode inner)
  let ?inner = "reference_lifetime_tokens lifetime @ reference_mut_tokens mode @ compound_type_tokens inner"
  obtain word rest where head: "prepend_reference ?inner = Atom PunctTok word # rest"
    by (rule prepend_reference_head)
  show ?thesis unfolding ReferenceType compound_type_tokens.simps reference_type_tokens_def head
    by (cases v; simp add: read_vis_def token_name_def)
qed

definition tuple_field_form_tokens where
  "tuple_field_form_tokens = (\<lambda>(v,t). visibility_tokens v @ compound_type_tokens t)"

definition tuple_field_form_ast where
  "tuple_field_form_ast = (\<lambda>(v,t). (v,compound_type_ast t))"

definition tuple_field_form_valid where
  "tuple_field_form_valid tab = (\<lambda>(v,t). compound_type_valid tab t)"

definition named_field_form_tokens where
  "named_field_form_tokens = (\<lambda>(v,s,i,t). visibility_tokens v @ parameter_tokens (Named Shared s i,t))"

definition named_field_form_ast where
  "named_field_form_ast = (\<lambda>(v,s,i,t). (v,i,compound_type_ast t))"

definition named_field_form_valid where
  "named_field_form_valid tab = (\<lambda>(v,s,i,t). parameter_valid tab (Named Shared s i,t))"

private lemma read_tuple_field_form:
  assumes valid: "tuple_field_form_valid tab f" and fuel: "2 * weight (tuple_field_form_tokens f) \<le> Suc k"
  shows "tuple_field (Suc k) tab (tuple_field_form_tokens f) = Some (tuple_field_form_ast f)"
proof -
  obtain v t where f: "f = (v,t)" by (cases f)
  have type: "compound_type_valid tab t" using valid unfolding f tuple_field_form_valid_def by simp
  have budget: "2 * weight (compound_type_tokens t) \<le> Suc k"
    using fuel unfolding f by (simp add: tuple_field_form_tokens_def; arith)
  have read: "read_type (Suc k) tab (compound_type_tokens t) = Some (compound_type_ast t,[])"
    using read_compound_type_at_boundary[OF type budget, of "[]"] by simp
  show ?thesis unfolding f tuple_field_form_tokens_def tuple_field_form_ast_def tuple_field_def
    by (simp only: prod.case read_visibility_before_compound_type[OF type]
        whole_def read Option.bind.simps option.case list.case option.map)
qed

private lemma read_named_field_form:
  assumes valid: "named_field_form_valid tab f" and fuel: "2 * weight (named_field_form_tokens f) \<le> Suc k"
  shows "named_field (Suc k) tab (named_field_form_tokens f) = Some (named_field_form_ast f)"
proof -
  obtain v s i t where f: "f = (v,s,i,t)" by (cases f; auto)
  have name: "decl_name s" "symbol tab s = Some i" and type: "compound_type_valid tab t"
    using valid unfolding f named_field_form_valid_def parameter_valid_def by simp_all
  have pub: "s \<noteq> ''pub''" using name(1) by (simp add: decl_name_def ty_ident_def)
  have take: "take_name tab (Atom NameTok s # ty_sym '':'' # compound_type_tokens t) =
     Some (i, ty_sym '':'' # compound_type_tokens t)" using name by simp
  have colon: "after_token (ty_sym '':'') (ty_sym '':'' # compound_type_tokens t) = Some (compound_type_tokens t)"
    by (simp add: after_token_def ty_sym_def)
  have budget: "2 * weight (compound_type_tokens t) \<le> Suc k"
    using fuel unfolding f by (simp add: named_field_form_tokens_def parameter_tokens_def; arith)
  have read: "read_type (Suc k) tab (compound_type_tokens t) = Some (compound_type_ast t,[])"
    using read_compound_type_at_boundary[OF type budget, of "[]"] by simp
  show ?thesis unfolding f named_field_form_tokens_def named_field_form_ast_def named_field_def
    by (simp only: prod.case parameter_tokens_def parameter_head_tokens.simps append_Cons append_Nil
        read_visibility[OF pub] take colon read whole_def Option.bind.simps
        option.case list.case option.map)
qed

private lemma opaque_visibility_before_comma:
  "opaque_angle_chunk (ty_sym '','') 0 (visibility_tokens v)"
  by (rule flat_chunk_angle_opaque; cases v; simp add: flat_chunk_def ty_sym_def)

private lemma opaque_tuple_field:
  assumes "tuple_field_form_valid tab x"
  shows "tuple_field_form_tokens x \<noteq> [] \<and> opaque_angle_chunk (ty_sym '','') 0 (tuple_field_form_tokens x)"
proof -
  obtain v t where x: "x = (v,t)" by (cases x)
  have t: "compound_type_valid tab t" using assms unfolding x by (simp add: tuple_field_form_valid_def)
  have child: "opaque_angle_chunk (ty_sym '','') 0 (compound_type_tokens t)"
    by (rule compound_type_opaque[OF t]; simp)
  have all: "opaque_angle_chunk (ty_sym '','') 0 (visibility_tokens v @ compound_type_tokens t)"
    by (rule opaque_angle_chunk_append[OF opaque_visibility_before_comma child])
  show ?thesis using compound_type_tokens_nonempty[OF t] all
    unfolding x by (simp add: tuple_field_form_tokens_def)
qed

private lemma opaque_named_field:
  assumes "named_field_form_valid tab x"
  shows "named_field_form_tokens x \<noteq> [] \<and> opaque_angle_chunk (ty_sym '','') 0 (named_field_form_tokens x)"
proof -
  obtain v s i t where x: "x = (v,s,i,t)" by (cases x; auto)
  have ready: "parameter_valid tab (Named Shared s i,t)"
    using assms unfolding x by (simp add: named_field_form_valid_def)
  have param: "parameter_tokens (Named Shared s i,t) \<noteq> []"
    "opaque_angle_chunk (ty_sym '','') 0 (parameter_tokens (Named Shared s i,t))"
    using opaque_parameter_before_comma[OF ready] by simp_all
  show ?thesis unfolding x named_field_form_tokens_def prod.case
    using opaque_angle_chunk_append[OF opaque_visibility_before_comma param(2)] param(1) by simp
qed

lemma read_tuple_field_forms:
  assumes valid: "list_all (tuple_field_form_valid tab) fs"
    and fuel: "2 * weight (join_tokens (ty_sym '','') (map tuple_field_form_tokens fs)) \<le> Suc k"
  shows "ty_map_options (tuple_field (Suc k) tab)
    (ty_csv (join_tokens (ty_sym '','') (map tuple_field_form_tokens fs))) = Some (map tuple_field_form_ast fs)"
proof -
  have entry: "tuple_field_form_tokens f \<noteq> [] \<and> opaque_angle_chunk (ty_sym '','') 0 (tuple_field_form_tokens f)"
    if "f \<in> set fs" for f
    by (rule opaque_tuple_field[where tab=tab]; use valid that in \<open>simp add: list_all_iff\<close>)
  have flat: "list_all (\<lambda>ts. ts \<noteq> [] \<and> opaque_angle_chunk (ty_sym '','') 0 ts) (map tuple_field_form_tokens fs)"
    unfolding list_all_iff
  proof (intro ballI)
    fix toks assume in_list: "toks \<in> set (map tuple_field_form_tokens fs)"
    obtain f where f: "f \<in> set fs" "toks = tuple_field_form_tokens f" using in_list by auto
    show "toks \<noteq> [] \<and> opaque_angle_chunk (ty_sym '','') 0 toks" unfolding f(2) by (rule entry[OF f(1)])
  qed
  have read: "list_all (\<lambda>f. tuple_field (Suc k) tab (tuple_field_form_tokens f) = Some (tuple_field_form_ast f)) fs"
    unfolding list_all_iff
  proof (intro ballI)
    fix f assume f: "f \<in> set fs"
    have member: "tuple_field_form_tokens f \<in> set (map tuple_field_form_tokens fs)" using f by simp
    have good: "tuple_field_form_valid tab f" using valid f unfolding list_all_iff by blast
    have budget: "2 * weight (tuple_field_form_tokens f) \<le> Suc k"
      using weight_join_contains[OF member, of "ty_sym '',''"] fuel by arith
    show "tuple_field (Suc k) tab (tuple_field_form_tokens f) = Some (tuple_field_form_ast f)"
      by (rule read_tuple_field_form[OF good budget])
  qed
  show ?thesis unfolding csv_of_angle_chunks[OF flat]
    by (rule read_complete_list[where reader="tuple_field (Suc k) tab" and encode=tuple_field_form_tokens
       and expected=tuple_field_form_ast, OF read])
qed

lemma read_named_field_forms:
  assumes valid: "list_all (named_field_form_valid tab) fs"
    and fuel: "2 * weight (join_tokens (ty_sym '','') (map named_field_form_tokens fs)) \<le> Suc k"
  shows "ty_map_options (named_field (Suc k) tab)
    (ty_csv (join_tokens (ty_sym '','') (map named_field_form_tokens fs))) = Some (map named_field_form_ast fs)"
proof -
  have entry: "named_field_form_tokens f \<noteq> [] \<and> opaque_angle_chunk (ty_sym '','') 0 (named_field_form_tokens f)"
    if "f \<in> set fs" for f
    by (rule opaque_named_field[where tab=tab]; use valid that in \<open>simp add: list_all_iff\<close>)
  have flat: "list_all (\<lambda>ts. ts \<noteq> [] \<and> opaque_angle_chunk (ty_sym '','') 0 ts) (map named_field_form_tokens fs)"
    unfolding list_all_iff
  proof (intro ballI)
    fix toks assume in_list: "toks \<in> set (map named_field_form_tokens fs)"
    obtain f where f: "f \<in> set fs" "toks = named_field_form_tokens f" using in_list by auto
    show "toks \<noteq> [] \<and> opaque_angle_chunk (ty_sym '','') 0 toks" unfolding f(2) by (rule entry[OF f(1)])
  qed
  have read: "list_all (\<lambda>f. named_field (Suc k) tab (named_field_form_tokens f) = Some (named_field_form_ast f)) fs"
    unfolding list_all_iff
  proof (intro ballI)
    fix f assume f: "f \<in> set fs"
    have member: "named_field_form_tokens f \<in> set (map named_field_form_tokens fs)" using f by simp
    have good: "named_field_form_valid tab f" using valid f unfolding list_all_iff by blast
    have budget: "2 * weight (named_field_form_tokens f) \<le> Suc k"
      using weight_join_contains[OF member, of "ty_sym '',''"] fuel by arith
    show "named_field (Suc k) tab (named_field_form_tokens f) = Some (named_field_form_ast f)"
      by (rule read_named_field_form[OF good budget])
  qed
  show ?thesis unfolding csv_of_angle_chunks[OF flat]
    by (rule read_complete_list[where reader="named_field (Suc k) tab" and encode=named_field_form_tokens
       and expected=named_field_form_ast, OF read])
qed

definition tuple_field_form_text where
  "tuple_field_form_text = (\<lambda>(v,t). vis_text v @ compound_type_text t)"

definition tuple_field_form_steps where
  "tuple_field_form_steps = (\<lambda>(v,t). visibility_steps v + compound_type_steps t)"

definition named_field_form_text where
  "named_field_form_text = (\<lambda>(v,s,i,t). vis_text v @ parameter_text (Named Shared s i,t))"

definition named_field_form_steps where
  "named_field_form_steps = (\<lambda>(v,s,i,t). visibility_steps v + parameter_steps (Named Shared s i,t))"

private lemma visible_piece_scans:
  assumes piece: "lexes_piece_before ending k chars ts"
    and starts: "chars = x # xs" "\<not> lx_space x"
  shows "lexes_piece_before ending (visibility_steps v + k) (vis_text v @ chars) (visibility_tokens v @ ts)"
  unfolding lexes_piece_before_def
proof (intro allI impI)
  fix n a st c rest
  assume end_char: "c = CHR '','' \<or> c = ending"
  let ?next = "chars @ c # rest"
  let ?intermediate = "rev (visibility_tokens v) @ a"
  have scan_vis: "lx_scan (visibility_steps v + (k+n)) (vis_text v @ ?next) a st =
       lx_scan (k+n) ?next ?intermediate st"
    using scan_visibility[OF starts(2), of v "k+n" "xs @ c # rest" a st]
    by (simp only: starts(1) append_Cons)
  show "lx_scan (visibility_steps v + k + n) ((vis_text v @ chars) @ c # rest) a st =
      lx_scan n (c # rest) (rev (visibility_tokens v @ ts) @ a) st"
    using trans[OF scan_vis scan_piece_before[OF piece end_char]]
    by (simp only: add.assoc append_assoc rev_append)
qed

private lemma visible_text_starts:
  assumes "\<exists>x xs. chars = x # xs \<and> \<not> lx_space x"
  shows "\<exists>x xs. vis_text v @ chars = x # xs \<and> \<not> lx_space x"
  using assms by (cases v; auto simp: lx_space_def)

lemma tuple_field_form_piece:
  assumes "tuple_field_form_valid tab f"
  shows "piece_valid_before (CHR '')'') tuple_field_form_steps tuple_field_form_text tuple_field_form_tokens f"
proof -
  obtain v t where f: "f = (v,t)" by (cases f)
  have t: "compound_type_valid tab t" using assms unfolding f tuple_field_form_valid_def by simp
  have piece: "lexes_piece (compound_type_steps t) (compound_type_text t) (compound_type_tokens t)"
    unfolding lexes_piece_def by (intro allI impI; rule scans[OF compound_type_lexes[OF t]]; blast)
  obtain x xs where start: "compound_type_text t = x # xs" "\<not> lx_space x"
    using compound_type_start[OF t] by blast
  show ?thesis using visible_piece_scans[OF piece start, of v] visible_text_starts[OF compound_type_start[OF t], of v]
    unfolding f tuple_field_form_steps_def tuple_field_form_text_def tuple_field_form_tokens_def piece_valid_before_def
    by (simp only: prod.case; blast)
qed

lemma named_field_form_piece:
  assumes "named_field_form_valid tab f"
  shows "piece_valid_before (CHR '' '') named_field_form_steps named_field_form_text named_field_form_tokens f"
proof -
  obtain v s i t where f: "f = (v,s,i,t)" by (cases f; auto)
  let ?p = "(Named Shared s i,t)"
  have p: "parameter_valid tab ?p"
    using assms unfolding f named_field_form_valid_def parameter_valid_def by simp
  have piece: "lexes_piece_before (CHR '' '') (parameter_steps ?p) (parameter_text ?p) (parameter_tokens ?p)"
    unfolding lexes_piece_before_def by (intro allI impI; rule scan_parameter[OF p]; blast)
  obtain x xs where start: "parameter_text ?p = x # xs" "\<not> lx_space x"
    using parameter_nonspace[OF p] by blast
  show ?thesis using visible_piece_scans[OF piece start, of v] visible_text_starts[OF parameter_nonspace[OF p], of v]
    unfolding f named_field_form_steps_def named_field_form_text_def named_field_form_tokens_def piece_valid_before_def
    by (simp only: prod.case; blast)
qed

lemma print_tuple_field_form:
  assumes "tuple_field_form_valid tab f"
  shows "(case tuple_field_form_ast f of (v,t) \<Rightarrow> vis_text v @ type_text tab t) = tuple_field_form_text f"
proof -
  obtain v t where f: "f = (v,t)" by (cases f)
  have t: "compound_type_valid tab t" using assms unfolding f tuple_field_form_valid_def by simp
  show ?thesis unfolding f tuple_field_form_text_def tuple_field_form_ast_def by (simp add: print_compound_type[OF t])
qed

lemma print_named_field_form:
  assumes "named_field_form_valid tab f"
  shows "(case named_field_form_ast f of (v,i,t) \<Rightarrow> vis_text v @ name_text tab i @ '': '' @ type_text tab t) = named_field_form_text f"
proof -
  obtain v s i t where f: "f = (v,s,i,t)" by (cases f; auto)
  have name: "symbol tab s = Some i" and t: "compound_type_valid tab t"
    using assms unfolding f named_field_form_valid_def parameter_valid_def by simp_all
  show ?thesis unfolding f named_field_form_text_def named_field_form_ast_def
    by (simp add: parameter_text_def print_compound_type[OF t] printed_name[OF name])
qed

datatype fields_form =
    UnitFieldsForm
  | TupleFieldsForm "(vis \<times> compound_type_form) list"
  | NamedFieldsForm "(vis \<times> string \<times> sym_id \<times> compound_type_form) list"

fun fields_form_valid where
  "fields_form_valid tab UnitFieldsForm = True"
| "fields_form_valid tab (TupleFieldsForm fs) = list_all (tuple_field_form_valid tab) fs"
| "fields_form_valid tab (NamedFieldsForm fs) = list_all (named_field_form_valid tab) fs"

fun fields_form_ast where
  "fields_form_ast UnitFieldsForm = FUnit"
| "fields_form_ast (TupleFieldsForm fs) = FTuple (map tuple_field_form_ast fs)"
| "fields_form_ast (NamedFieldsForm fs) = FNamed (map named_field_form_ast fs)"

fun fields_form_tokens where
  "fields_form_tokens UnitFieldsForm = []"
| "fields_form_tokens (TupleFieldsForm fs) = [Group Round (join_tokens (ty_sym '','') (map tuple_field_form_tokens fs))]"
| "fields_form_tokens (NamedFieldsForm fs) = [Group Curly (join_tokens (ty_sym '','') (map named_field_form_tokens fs))]"

fun fields_form_text where
  "fields_form_text UnitFieldsForm = []"
| "fields_form_text (TupleFieldsForm fs) = parens (comma_join (map tuple_field_form_text fs))"
| "fields_form_text (NamedFieldsForm fs) = '' '' @ braces (comma_join (map named_field_form_text fs))"

fun fields_form_steps where
  "fields_form_steps UnitFieldsForm = 0"
| "fields_form_steps (TupleFieldsForm fs) = 2 + comma_list_steps tuple_field_form_steps fs"
| "fields_form_steps (NamedFieldsForm fs) =
      (if fs = [] then 3 else 5 + comma_list_steps named_field_form_steps fs)"

fun struct_end_tokens where
  "struct_end_tokens (NamedFieldsForm _) = []"
| "struct_end_tokens _ = [ty_sym '';'']"

fun struct_end_text where
  "struct_end_text (NamedFieldsForm _) = []"
| "struct_end_text _ = '';''"

lemma read_plain_struct_fields:
  assumes valid: "fields_form_valid tab f" and fuel: "2 * weight (fields_form_tokens f) \<le> Suc k"
  shows "struct_tail (Suc k) tab (fields_form_tokens f @ struct_end_tokens f @ rest) =
    Some (([],fields_form_ast f),rest)"
proof (cases f)
  case UnitFieldsForm
  then show ?thesis by (simp add: struct_tail_def read_where_def after_token_def token_name_def ty_sym_def)
next
  case (TupleFieldsForm fs)
  have fields: "list_all (tuple_field_form_valid tab) fs" using valid unfolding TupleFieldsForm by simp
  have budget: "2 * weight (join_tokens (ty_sym '','') (map tuple_field_form_tokens fs)) \<le> Suc k"
    using fuel unfolding TupleFieldsForm by (simp only: fields_form_tokens.simps weight_nil_cons group_token_count; arith)
  show ?thesis unfolding TupleFieldsForm
    by (simp add: struct_tail_def read_tuple_field_forms[OF fields budget, unfolded ty_sym_def] read_where_def after_token_def token_name_def ty_sym_def)
next
  case (NamedFieldsForm fs)
  have fields: "list_all (named_field_form_valid tab) fs" using valid unfolding NamedFieldsForm by simp
  have budget: "2 * weight (join_tokens (ty_sym '','') (map named_field_form_tokens fs)) \<le> Suc k"
    using fuel unfolding NamedFieldsForm by (simp only: fields_form_tokens.simps weight_nil_cons group_token_count; arith)
  show ?thesis unfolding NamedFieldsForm
    by (simp add: struct_tail_def read_named_field_forms[OF fields budget] read_where_def token_name_def)
qed

lemma read_variant_field_form:
  assumes valid: "fields_form_valid tab f" and fuel: "2 * weight (fields_form_tokens f) \<le> Suc k"
  shows "whole (read_fields (Suc k) tab) (fields_form_tokens f) = Some (fields_form_ast f)"
proof (cases f)
  case UnitFieldsForm
  then show ?thesis by (simp add: whole_def)
next
  case (TupleFieldsForm fs)
  have good: "list_all (tuple_field_form_valid tab) fs" using valid unfolding TupleFieldsForm by simp
  have budget: "2 * weight (join_tokens (ty_sym '','') (map tuple_field_form_tokens fs)) \<le> Suc k"
    using fuel unfolding TupleFieldsForm by (simp only: fields_form_tokens.simps weight_nil_cons group_token_count; arith)
  show ?thesis unfolding TupleFieldsForm
    by (simp add: whole_def read_tuple_field_forms[OF good budget])
next
  case (NamedFieldsForm fs)
  have good: "list_all (named_field_form_valid tab) fs" using valid unfolding NamedFieldsForm by simp
  have budget: "2 * weight (join_tokens (ty_sym '','') (map named_field_form_tokens fs)) \<le> Suc k"
    using fuel unfolding NamedFieldsForm by (simp only: fields_form_tokens.simps weight_nil_cons group_token_count; arith)
  show ?thesis unfolding NamedFieldsForm
    by (simp add: whole_def read_named_field_forms[OF good budget])
qed

lemma print_fields_form:
  assumes "fields_form_valid tab f"
  shows "fields_text tab (fields_form_ast f) = fields_form_text f"
proof (cases f)
  case UnitFieldsForm
  then show ?thesis by simp
next
  case (TupleFieldsForm fs)
  have fs: "list_all (tuple_field_form_valid tab) fs" using assms unfolding TupleFieldsForm by simp
  have texts: "map (\<lambda>(v,t). vis_text v @ type_text tab t) (map tuple_field_form_ast fs) =
       map tuple_field_form_text fs"
    unfolding map_map
  proof (rule map_cong[OF refl])
    fix x assume x: "x \<in> set fs"
    have valid: "tuple_field_form_valid tab x" using fs x unfolding list_all_iff by blast
    show "((\<lambda>(v,t). vis_text v @ type_text tab t) \<circ> tuple_field_form_ast) x = tuple_field_form_text x"
      by (simp only: comp_apply print_tuple_field_form[OF valid])
  qed
  show ?thesis unfolding TupleFieldsForm by (simp only: fields_form_ast.simps fields_text.simps fields_form_text.simps texts)
next
  case (NamedFieldsForm fs)
  have fs: "list_all (named_field_form_valid tab) fs" using assms unfolding NamedFieldsForm by simp
  have texts: "map (\<lambda>(v,i,t). vis_text v @ name_text tab i @ '': '' @ type_text tab t) (map named_field_form_ast fs) =
       map named_field_form_text fs"
    unfolding map_map
  proof (rule map_cong[OF refl])
    fix x assume x: "x \<in> set fs"
    have valid: "named_field_form_valid tab x" using fs x unfolding list_all_iff by blast
    show "((\<lambda>(v,i,t). vis_text v @ name_text tab i @ '': '' @ type_text tab t) \<circ> named_field_form_ast) x =
      named_field_form_text x"
      by (simp only: comp_apply print_named_field_form[OF valid])
  qed
  show ?thesis unfolding NamedFieldsForm by (simp only: fields_form_ast.simps fields_text.simps fields_form_text.simps texts)
qed

private lemma field_lists_before_round:
  assumes "list_all (tuple_field_form_valid tab) fs"
  shows "list_all (piece_valid_before (CHR '')'') tuple_field_form_steps tuple_field_form_text tuple_field_form_tokens) fs"
  unfolding list_all_iff
proof (intro ballI)
  fix x assume "x \<in> set fs"
  then have valid: "tuple_field_form_valid tab x" using assms unfolding list_all_iff by blast
  show "piece_valid_before (CHR '')'') tuple_field_form_steps tuple_field_form_text tuple_field_form_tokens x"
    by (rule tuple_field_form_piece[OF valid])
qed

private lemma field_lists_before_space:
  assumes "list_all (named_field_form_valid tab) fs"
  shows "list_all (piece_valid_before (CHR '' '') named_field_form_steps named_field_form_text named_field_form_tokens) fs"
  unfolding list_all_iff
proof (intro ballI)
  fix x assume "x \<in> set fs"
  then have valid: "named_field_form_valid tab x" using assms unfolding list_all_iff by blast
  show "piece_valid_before (CHR '' '') named_field_form_steps named_field_form_text named_field_form_tokens x"
    by (rule named_field_form_piece[OF valid])
qed

private lemma named_field_list_start:
  assumes valid: "list_all (named_field_form_valid tab) fs" and nonempty: "fs \<noteq> []"
  shows "\<exists>x xs. comma_join (map named_field_form_text fs) = x # xs \<and> \<not> lx_space x"
proof -
  obtain f tail where fs: "fs = f # tail" using nonempty by (cases fs; auto)
  have ready: "piece_valid_before (CHR '' '') named_field_form_steps named_field_form_text named_field_form_tokens f"
    using field_lists_before_space[OF valid] unfolding fs by simp
  obtain c cs where starts: "named_field_form_text f = c # cs" "\<not> lx_space c"
    using ready unfolding piece_valid_before_def by blast
  show ?thesis unfolding fs using starts by (cases tail; simp add: comma_join_def; blast)
qed

lemma scan_fields_form:
  assumes "fields_form_valid tab f"
  shows "lx_scan (fields_form_steps f + n) (fields_form_text f @ rest) a st =
     lx_scan n rest (rev (fields_form_tokens f) @ a) st"
proof (cases f)
  case UnitFieldsForm
  then show ?thesis by simp
next
  case (TupleFieldsForm fs)
  let ?ts = "join_tokens (ty_sym '','') (map tuple_field_form_tokens fs)"
  let ?frame = "(Round,a) # st"
  let ?budget = "comma_list_steps tuple_field_form_steps fs + Suc n"
  have fs: "list_all (tuple_field_form_valid tab) fs" using assms unfolding TupleFieldsForm by simp
  have scan: "lx_scan ?budget (comma_join (map tuple_field_form_text fs) @ CHR '')'' # rest) [] ?frame =
       lx_scan (Suc n) (CHR '')'' # rest) (rev ?ts) ?frame"
    using scan_comma_list[OF field_lists_before_round[OF fs], of "Suc n" rest "[]" ?frame] by (simp only: append_Nil2)
  have end_scan: "lx_scan (Suc n) (CHR '')'' # rest) (rev ?ts) ?frame =
       lx_scan n rest (Group Round ?ts # a) st" by (simp only: scan_close rev_rev_ident)
  have fuel: "2 + comma_list_steps tuple_field_form_steps fs + n = Suc ?budget" by simp
  show ?thesis unfolding TupleFieldsForm fields_form_steps.simps fields_form_text.simps fields_form_tokens.simps
    using trans[OF scan end_scan] by (simp only: fuel parens_def enclosure_def append_assoc append_Cons append_Nil
       scan_open rev.simps)
next
  case (NamedFieldsForm fs)
  have fs: "list_all (named_field_form_valid tab) fs" using assms unfolding NamedFieldsForm by simp
  let ?text = "comma_join (map named_field_form_text fs)"
  let ?tokens = "join_tokens (ty_sym '','') (map named_field_form_tokens fs)"
  let ?k = "comma_list_steps named_field_form_steps fs"
  let ?c = "if ?text = [] then 2 else ?k + 4"
  have empty: "?text = [] \<longleftrightarrow> fs = []"
    using named_field_list_start[OF fs] by (cases fs; auto simp: comma_join_def)
  have parse: "lx_scan (?c + n) (braces ?text @ rest) a st = lx_scan n rest (Group Curly ?tokens # a) st"
  proof (rule scan_braced_items)
    show "?text = [] \<Longrightarrow> ?tokens = []" by (simp add: empty)
    show "?text \<noteq> [] \<Longrightarrow> \<exists>c cs. ?text = c # cs \<and> \<not> lx_space c"
      by (intro named_field_list_start[OF fs]; simp add: empty)
    show "\<And>q s b stack. lx_scan (?k + q) (?text @ CHR '' '' # s) b stack =
          lx_scan q (CHR '' '' # s) (rev ?tokens @ b) stack"
      by (rule scan_comma_list_before[OF field_lists_before_space[OF fs]])
  qed
  obtain cs where first: "braces ?text = CHR ''{'' # cs"
    by (cases "?text = []"; auto simp: braces_def)
  have gap: "\<not> lx_space (CHR ''{'')" by (simp add: lx_space_def)
  have fuel: "(if fs = [] then 3 else 5 + ?k) + n = Suc (?c+n)" by (simp add: empty)
  show ?thesis unfolding NamedFieldsForm fields_form_steps.simps fields_form_text.simps fields_form_tokens.simps
    using parse by (simp only: fuel first append_Cons append_Nil scan_space[OF gap] rev.simps)
qed

private lemma tuple_field_form_fuel:
  assumes "tuple_field_form_valid tab f"
  shows "tuple_field_form_steps f \<le> length (tuple_field_form_text f)"
proof -
  obtain v t where f: "f = (v,t)" by (cases f)
  have good: "compound_type_valid tab t" using assms unfolding f tuple_field_form_valid_def by simp
  show ?thesis using visibility_fuel[of v] compound_type_text_fuel[OF good]
    unfolding f tuple_field_form_steps_def tuple_field_form_text_def by simp
qed

private lemma named_field_form_fuel:
  assumes "named_field_form_valid tab f"
  shows "named_field_form_steps f \<le> length (named_field_form_text f)"
proof -
  obtain v s i t where f: "f = (v,s,i,t)" by (cases f; auto)
  let ?p = "(Named Shared s i,t)"
  have typed: "list_all (parameter_valid tab) [?p]"
    using assms unfolding f named_field_form_valid_def parameter_valid_def by simp
  have bound: "parameter_steps ?p \<le> length (parameter_text ?p)"
    using parameter_list_steps_bound[OF typed]
    by (simp add: comma_join_def)
  show ?thesis using visibility_fuel[of v] bound
    unfolding f named_field_form_steps_def named_field_form_text_def by simp
qed

lemma fields_form_fuel:
  assumes "fields_form_valid tab f"
  shows "fields_form_steps f \<le> length (fields_form_text f)"
proof (cases f)
  case UnitFieldsForm
  then show ?thesis by simp
next
  case (TupleFieldsForm fs)
  have ready: "list_all (tuple_field_form_valid tab) fs" using assms unfolding TupleFieldsForm by simp
  have each: "list_all (\<lambda>x. tuple_field_form_steps x \<le> length (tuple_field_form_text x)) fs"
    unfolding list_all_iff
  proof (intro ballI)
    fix x assume "x \<in> set fs"
    then have x: "tuple_field_form_valid tab x" using ready unfolding list_all_iff by blast
    show "tuple_field_form_steps x \<le> length (tuple_field_form_text x)" by (rule tuple_field_form_fuel[OF x])
  qed
  show ?thesis using comma_list_fuel[where steps=tuple_field_form_steps and representation=tuple_field_form_text, OF each]
    unfolding TupleFieldsForm by (simp add: parens_def enclosure_def)
next
  case (NamedFieldsForm fs)
  have ready: "list_all (named_field_form_valid tab) fs" using assms unfolding NamedFieldsForm by simp
  have each: "list_all (\<lambda>x. named_field_form_steps x \<le> length (named_field_form_text x)) fs"
    unfolding list_all_iff
  proof (intro ballI)
    fix x assume "x \<in> set fs"
    then have x: "named_field_form_valid tab x" using ready unfolding list_all_iff by blast
    show "named_field_form_steps x \<le> length (named_field_form_text x)" by (rule named_field_form_fuel[OF x])
  qed
  have bound: "comma_list_steps named_field_form_steps fs \<le> length (comma_join (map named_field_form_text fs))"
    by (rule comma_list_fuel[where steps=named_field_form_steps and representation=named_field_form_text, OF each])
  show ?thesis
  proof (cases "fs = []")
    case True
    then show ?thesis unfolding NamedFieldsForm by (simp add: braces_def comma_join_def)
  next
    case False
    obtain c cs where content: "comma_join (map named_field_form_text fs) = c # cs"
      using named_field_list_start[OF ready False] by blast
    show ?thesis unfolding NamedFieldsForm using False content bound by (simp add: braces_def; arith)
  qed
qed

lemma read_source_tuple_field_form:
  assumes read: "tuple_field k tab ts = Some (v,t)"
    and src: "list_all (source_token_valid tab) ts" and simple: "source_compound_type t"
  shows "\<exists>f. (tuple_field_form_valid tab f \<and> printed_token_names_known tab (tuple_field_form_tokens f)) \<and>
               tuple_field_form_ast f = (v,t)"
proof -
  obtain body where vis: "read_vis ts = Some (v,body)" and read: "whole (read_type k tab) body = Some t"
    using read unfolding tuple_field_def by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some split: prod.splits)
  have parsed: "read_type k tab body = Some (t,[])"
    using read by (auto simp: whole_def split: option.splits prod.splits list.splits)
  have source: "list_all (source_token_valid tab) body" using src
    unfolding read_visibility_tokens[OF vis] by (simp add: list_all_append)
  obtain form where forms: "compound_type_valid tab form" "compound_type_ast form = t"
    using read_source_compound_type[OF parsed source simple] by blast
  have type_names: "printed_token_names_known tab (compound_type_tokens form)"
    by (rule compound_type_names_known[OF forms(1)])
  have names: "printed_token_names_known tab (visibility_tokens v)" by (rule read_visibility_names_known[OF vis src])
  show ?thesis using forms type_names names by (intro exI[of _ "(v,form)"]; simp add: tuple_field_form_valid_def
    tuple_field_form_ast_def tuple_field_form_tokens_def printed_token_names_known_def list_all_append)
qed

lemma read_source_named_field_form:
  assumes read: "named_field k tab ts = Some (v,i,t)"
    and src: "list_all (source_token_valid tab) ts" and simple: "source_compound_type t"
  shows "\<exists>f. (named_field_form_valid tab f \<and> printed_token_names_known tab (named_field_form_tokens f)) \<and>
               named_field_form_ast f = (v,i,t)"
proof -
  obtain head tail body where vis: "read_vis ts = Some (v,head)"
    and name: "take_name tab head = Some (i,tail)" and colon: "after_token (ty_sym '':'') tail = Some body"
    and read: "whole (read_type k tab) body = Some t"
    using read unfolding named_field_def by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some split: prod.splits)
  have head: "list_all (source_token_valid tab) head" using src
    unfolding read_visibility_tokens[OF vis] by (simp add: list_all_append)
  obtain s where shape: "head = Atom NameTok s # tail" and spell: "printed_identifier s"
    and sym: "symbol tab s = Some i" and decl: "decl_name s"
    by (rule read_source_declared_name[OF name source_tokens_are_lexed[OF head]])
  have token: "source_token_valid tab (Atom NameTok s)" and tail: "list_all (source_token_valid tab) tail"
    using head unfolding shape by simp_all
  have body: "list_all (source_token_valid tab) body" by (rule after_token_preserves_source[OF tail colon])
  have parsed: "read_type k tab body = Some (t,[])"
    using read by (auto simp: whole_def split: option.splits prod.splits list.splits)
  obtain form where forms: "compound_type_valid tab form" "compound_type_ast form = t"
    using read_source_compound_type[OF parsed body simple] by blast
  have type_names: "printed_token_names_known tab (compound_type_tokens form)"
    by (rule compound_type_names_known[OF forms(1)])
  have vis_names: "printed_token_names_known tab (visibility_tokens v)" by (rule read_visibility_names_known[OF vis src])
  have names: "printed_token_names_known tab (named_field_form_tokens (v,s,i,form))"
    using token vis_names type_names
    by (simp add: source_token_valid_def printed_token_names_known_def named_field_form_tokens_def
        parameter_tokens_def ty_sym_def list_all_append)
  show ?thesis using forms(1,2) spell sym decl names
    by (intro exI[of _ "(v,s,i,form)"]; simp add: parameter_valid_def named_field_form_valid_def named_field_form_ast_def)
qed

fun source_plain_fields where
  "source_plain_fields FUnit = True"
| "source_plain_fields (FTuple fs) = list_all (\<lambda>(v,t). source_compound_type t) fs"
| "source_plain_fields (FNamed fs) = list_all (\<lambda>(v,i,t). source_compound_type t) fs"

private lemma joined_field_names:
  assumes "list_all (printed_token_names_known tab) parts"
  shows "printed_token_names_known tab (join_tokens (ty_sym '','') parts)"
  using assms
  by (induction parts; simp add: printed_token_names_known_def ty_sym_def list_all_append)

lemma read_source_fields_list:
  assumes read: "ty_map_options reader (ty_csv ts) = Some fields"
    and source: "list_all (source_token_valid tab) ts"
    and good: "list_all output_valid fields"
    and element: "\<And>x y. list_all (source_token_valid tab) x \<Longrightarrow> output_valid y \<Longrightarrow>
       reader x = Some y \<Longrightarrow> \<exists>f. (valid f \<and> printed_token_names_known tab (tokens f)) \<and> ast f = y"
  shows "\<exists>forms. list_all valid forms \<and> map ast forms = fields \<and>
      printed_token_names_known tab (join_tokens (ty_sym '','') (map tokens forms))"
proof -
  have images: "\<exists>forms. list_all (\<lambda>f. valid f \<and> printed_token_names_known tab (tokens f)) forms \<and> map ast forms = fields"
    by (rule shaped_reader_list_images[OF read ty_csv_keeps_tokens[OF source] good]; rule element)
  then obtain forms where forms: "list_all (\<lambda>f. valid f \<and> printed_token_names_known tab (tokens f)) forms"
    "map ast forms = fields" by blast
  have valid: "list_all valid forms" using forms(1) unfolding list_all_iff by blast
  have known: "list_all (printed_token_names_known tab) (map tokens forms)"
    using forms(1) unfolding list_all_iff by auto
  show ?thesis using valid forms(2) joined_field_names[OF known] by blast
qed

private lemma read_source_tuple_fields:
  assumes read: "ty_map_options (tuple_field k tab) (ty_csv ts) = Some fs"
    and source: "list_all (source_token_valid tab) ts"
    and good: "list_all (\<lambda>(v,t). source_compound_type t) fs"
  shows "\<exists>forms. list_all (tuple_field_form_valid tab) forms \<and> map tuple_field_form_ast forms = fs \<and>
      printed_token_names_known tab (join_tokens (ty_sym '','') (map tuple_field_form_tokens forms))"
proof (rule read_source_fields_list[OF read source good])
  fix tokens field
  assume source: "list_all (source_token_valid tab) tokens" and simple: "case field of (v,t) \<Rightarrow> source_compound_type t"
    and read: "tuple_field k tab tokens = Some field"
  obtain v t where field: "field = (v,t)" by (cases field)
  have simple: "source_compound_type t" using simple unfolding field by simp
  show "\<exists>f. (tuple_field_form_valid tab f \<and> printed_token_names_known tab (tuple_field_form_tokens f)) \<and>
      tuple_field_form_ast f = field"
    unfolding field by (rule read_source_tuple_field_form[OF read[unfolded field] source simple])
qed

private lemma read_source_named_fields:
  assumes read: "ty_map_options (named_field k tab) (ty_csv ts) = Some fs"
    and source: "list_all (source_token_valid tab) ts"
    and good: "list_all (\<lambda>(v,i,t). source_compound_type t) fs"
  shows "\<exists>forms. list_all (named_field_form_valid tab) forms \<and> map named_field_form_ast forms = fs \<and>
      printed_token_names_known tab (join_tokens (ty_sym '','') (map named_field_form_tokens forms))"
proof (rule read_source_fields_list[OF read source good])
  fix tokens field
  assume source: "list_all (source_token_valid tab) tokens" and simple: "case field of (v,i,t) \<Rightarrow> source_compound_type t"
    and read: "named_field k tab tokens = Some field"
  obtain v i t where field: "field = (v,i,t)" by (cases field; auto)
  have simple: "source_compound_type t" using simple unfolding field by simp
  show "\<exists>f. (named_field_form_valid tab f \<and> printed_token_names_known tab (named_field_form_tokens f)) \<and>
      named_field_form_ast f = field"
    unfolding field by (rule read_source_named_field_form[OF read[unfolded field] source simple])
qed

lemma read_source_fields_form:
  assumes read: "read_fields k tab tokens = Some (fs,rest)"
    and source: "list_all (source_token_valid tab) tokens" and simple: "source_plain_fields fs"
  shows "\<exists>f. fields_form_valid tab f \<and> fields_form_ast f = fs \<and>
      printed_token_names_known tab (fields_form_tokens f) \<and> list_all (source_token_valid tab) rest"
proof (cases tokens)
  case Nil
  from read source show ?thesis unfolding Nil
    by (intro exI[of _ UnitFieldsForm]; simp add: printed_token_names_known_def)
next
  case (Cons x ts)
  show ?thesis
  proof (cases x)
    case (Atom kind name)
    from read source show ?thesis unfolding Cons Atom
      by (intro exI[of _ UnitFieldsForm]; simp add: printed_token_names_known_def)
  next
    case (Group d body)
    have group: "source_token_valid tab (Group d body)" and tail: "list_all (source_token_valid tab) ts"
      using source unfolding Cons Group by simp_all
    have body: "list_all (source_token_valid tab) body"
      using group by (simp add: source_token_valid_def list_all_iff)
    show ?thesis
    proof (cases d)
      case Round
      obtain fields where read: "ty_map_options (tuple_field k tab) (ty_csv body) = Some fields"
        and ast: "fs = FTuple fields" and rest: "rest = ts"
        using assms(1) unfolding Cons Group Round by (auto simp: map_option_eq_Some)
      have target: "list_all (\<lambda>(v,t). source_compound_type t) fields" using simple unfolding ast by simp
      obtain forms where forms: "list_all (tuple_field_form_valid tab) forms" "map tuple_field_form_ast forms = fields"
        "printed_token_names_known tab (join_tokens (ty_sym '','') (map tuple_field_form_tokens forms))"
        using read_source_tuple_fields[OF read body target] by blast
      show ?thesis using forms tail
        by (intro exI[of _ "TupleFieldsForm forms"]; simp add: ast rest printed_token_names_known_def)
    next
      case Curly
      obtain fields where read: "ty_map_options (named_field k tab) (ty_csv body) = Some fields"
        and ast: "fs = FNamed fields" and rest: "rest = ts"
        using assms(1) unfolding Cons Group Curly by (auto simp: map_option_eq_Some)
      have target: "list_all (\<lambda>(v,i,t). source_compound_type t) fields" using simple unfolding ast by simp
      obtain forms where forms: "list_all (named_field_form_valid tab) forms" "map named_field_form_ast forms = fields"
        "printed_token_names_known tab (join_tokens (ty_sym '','') (map named_field_form_tokens forms))"
        using read_source_named_fields[OF read body target] by blast
      show ?thesis using forms tail
        by (intro exI[of _ "NamedFieldsForm forms"]; simp add: ast rest printed_token_names_known_def)
    next
      case Square
      from read source show ?thesis unfolding Cons Group Square
        by (intro exI[of _ UnitFieldsForm]; simp add: printed_token_names_known_def)
    qed
  qed
qed

end

end
