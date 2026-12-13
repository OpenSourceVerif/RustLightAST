theory Roundtrip_Bound_Forms
  imports Roundtrip_Parameters Roundtrip_Type_Arguments
begin

datatype written_bound_form =
    WrittenTraitBound plain_type_path
  | WrittenAppliedBound plain_type_path "type_path_tree list" "ty list"
  | WrittenLifetimeBound string lt

context begin

fun written_bound_ast where
  "written_bound_ast (WrittenTraitBound p) = BTrait (plain_type_ids p) []"
| "written_bound_ast (WrittenAppliedBound p fs ts) =
    BTrait (plain_type_ids p) ts"
| "written_bound_ast (WrittenLifetimeBound s a) = BLifetime a"

fun written_bound_valid where
  "written_bound_valid tab (WrittenTraitBound p) = plain_path_valid tab p"
| "written_bound_valid tab (WrittenAppliedBound p fs ts) =
    (fs \<noteq> [] \<and> type_path_tree_valid tab (TypePathTree p fs) \<and> map (type_path_tree_ast tab) fs = ts)"
| "written_bound_valid tab (WrittenLifetimeBound s a) = reference_lifetime_valid tab (Some (s,a))"

fun written_bound_tokens where
  "written_bound_tokens (WrittenTraitBound p) = plain_type_tokens p"
| "written_bound_tokens (WrittenAppliedBound p fs ts) =
    complete_type_prefix_tokens (type_path_tree_prefix (TypePathTree p fs))"
| "written_bound_tokens (WrittenLifetimeBound s a) = [Atom NameTok (CHR 0x27 # s)]"

fun written_bound_text where
  "written_bound_text (WrittenTraitBound p) = plain_type_text p"
| "written_bound_text (WrittenAppliedBound p fs ts) =
    complete_type_prefix_text (type_path_tree_prefix (TypePathTree p fs))"
| "written_bound_text (WrittenLifetimeBound s a) = CHR 0x27 # s"

fun written_bound_steps where
  "written_bound_steps (WrittenTraitBound p) = plain_type_steps p"
| "written_bound_steps (WrittenAppliedBound p fs ts) =
    complete_type_prefix_steps (type_path_tree_prefix (TypePathTree p fs))"
| "written_bound_steps (WrittenLifetimeBound s a) = 1"

private lemma read_bound_written_path:
  assumes path: "plain_path_valid tab p"
  shows "read_path tab (plain_type_tokens p) = Some (plain_type_ids p,[])"
proof (cases p)
  case (PlainRelative names)
  have names: "written_path_names tab names" "names \<noteq> []" using path unfolding PlainRelative by simp_all
  have ending: "path_end []" by simp
  show ?thesis unfolding PlainRelative plain_type_tokens.simps plain_type_ids.simps
    using read_relative_written_path[OF names ending] by simp
next
  case (PlainAbsolute r names)
  have names: "written_path_names tab names" "names \<noteq> []" "symbol tab [] = Some r"
    using path unfolding PlainAbsolute by simp_all
  have ending: "path_end []" by simp
  show ?thesis unfolding PlainAbsolute
    using read_absolute_written_path[OF names(1,2) ending names(3)] by simp
qed

private lemma path_token_no_lifetime:
  assumes read: "read_path tab [t] = Some (ids,[])"
  shows "read_lifetime tab t = None"
  using read by (cases t; auto simp: ty_ident_def split: lex_kind.splits if_splits)

lemma read_written_bound:
  assumes valid: "written_bound_valid tab f"
    and fuel: "2 * weight (written_bound_tokens f) \<le> n"
  shows "read_bound n tab (written_bound_tokens f) = Some (written_bound_ast f)"
proof (cases f)
  case (WrittenTraitBound p)
  have path: "plain_path_valid tab p" using valid unfolding WrittenTraitBound by simp
  let ?ts = "plain_type_tokens p"
  have read: "read_path tab ?ts = Some (plain_type_ids p,[])" by (rule read_bound_written_path[OF path])
  show ?thesis unfolding WrittenTraitBound written_bound_tokens.simps written_bound_ast.simps read_bound_def
    using read path_token_no_lifetime[of tab]
    by (cases ?ts; auto simp: whole_def split: list.splits)
next
  case (WrittenAppliedBound p fs ts)
  let ?t = "TypePathTree p fs"
  let ?args = "map type_path_tree_prefix fs"
  let ?body = "join_type_prefixes ?args"
  let ?tail = "type_prefix_tokens ?body @ closing_angle_tokens (Suc (type_closing_count ?body))"
  let ?suffix = "ty_sym ''<'' # ?tail"
  have nonempty: "fs \<noteq> []" and path: "plain_path_valid tab p"
    and args: "list_all (type_path_tree_valid tab) fs" and types: "map (type_path_tree_ast tab) fs = ts"
    using valid unfolding WrittenAppliedBound by simp_all
  have layout: "written_bound_tokens f = plain_type_tokens p @ ?suffix"
    unfolding WrittenAppliedBound by (simp add: nonempty generic_type_path_prefix_def complete_type_prefix_tokens_def Let_def)
  have depth: "list_all (\<lambda>g. type_path_tree_depth g \<le> n) fs"
    unfolding list_all_iff
  proof (intro ballI)
    fix g assume g: "g \<in> set fs"
    have member: "type_path_tree_prefix g \<in> set ?args" using g by simp
    have good: "type_path_tree_valid tab g" using args g by (simp add: list_all_iff)
    show "type_path_tree_depth g \<le> n"
      using type_path_tree_weight[OF good] joined_type_prefix_weight[OF member] fuel
      unfolding layout by (simp only: weight_append weight_nil_cons; arith)
  qed
  have tokens: "complete_type_prefix_tokens (turbofish_prefix ?args) = ty_sym ''::'' # ?suffix"
    by (simp add: complete_type_prefix_tokens_def turbofish_prefix_def Let_def)
  have parse: "generic_args n tab (ty_sym ''::'' # ?suffix) = Some (ts,[])"
    using read_printed_turbofish[OF args depth, of "[]"] by (simp only: tokens types append_Nil2)
  obtain inner where angles: "ty_open_angles ?suffix = Some (inner,[])"
    and parsed: "ty_map_options (whole (read_type n tab)) (ty_csv inner) = Some ts"
    using parse unfolding generic_args_def
    by (auto simp: ty_sym_def Option.bind_eq_Some_conv split: prod.splits)
  have read: "read_path tab (written_bound_tokens f) = Some (plain_type_ids p,?suffix)"
    unfolding layout by (rule read_path_before_angle[OF path])
  obtain a b rest where long: "written_bound_tokens f = a # b # rest"
    using plain_path_tokens_nonempty'[OF path] unfolding layout by (cases "plain_type_tokens p"; simp; case_tac list; auto)
  show ?thesis unfolding written_bound_ast.simps read_bound_def
    using read angles parsed unfolding long
    unfolding WrittenAppliedBound written_bound_ast.simps
    by (simp only: list.case Option.bind.simps prod.case if_True refl option.map)
next
  case (WrittenLifetimeBound s a)
  show ?thesis using valid unfolding WrittenLifetimeBound
    by (simp add: read_bound_def reference_lifetime_valid_def)
qed

lemma print_written_bound:
  assumes valid: "written_bound_valid tab f"
  shows "bound_text tab (written_bound_ast f) = written_bound_text f"
proof (cases f)
  case (WrittenTraitBound p)
  have "plain_path_valid tab p" using valid unfolding WrittenTraitBound by simp
  then show ?thesis unfolding WrittenTraitBound
    by (cases p; simp add: angles_def print_relative_written_path print_absolute_written_path)
next
  case (WrittenAppliedBound p fs ts)
  have nonempty: "fs \<noteq> []" and path: "plain_path_valid tab p"
    and args: "list_all (type_path_tree_valid tab) fs" and types: "map (type_path_tree_ast tab) fs = ts"
    using valid unfolding WrittenAppliedBound by simp_all
  have pname: "path_text tab (plain_type_ids p) = plain_type_text p"
    using path by (cases p; simp add: print_relative_written_path print_absolute_written_path)
  have arg_text: "map (type_text tab) ts = map complete_type_prefix_text (map type_path_tree_prefix fs)"
    unfolding types[symmetric] using args by (auto simp: map_eq_conv map_map comp_def list_all_iff print_type_path_tree)
  have layout: "complete_type_prefix_text (generic_type_path_prefix p (map type_path_tree_prefix fs)) =
      plain_type_text p @ angles (map complete_type_prefix_text (map type_path_tree_prefix fs))"
    using nonempty by (intro print_generic_path_arguments; simp)
  show ?thesis unfolding WrittenAppliedBound by (simp add: nonempty pname arg_text layout)
next
  case (WrittenLifetimeBound s a)
  have read: "read_lifetime tab (Atom NameTok (CHR 0x27 # s)) = Some a"
    using valid unfolding WrittenLifetimeBound by (simp add: reference_lifetime_valid_def)
  then show ?thesis unfolding WrittenLifetimeBound by (auto simp: printed_name split: if_splits option.splits)
qed

lemma written_bound_names:
  assumes valid: "written_bound_valid tab f"
  shows "printed_token_names_known tab (written_bound_tokens f)"
proof (cases f)
  case (WrittenTraitBound path)
  have valid: "plain_path_valid tab path" using valid WrittenTraitBound by simp
  show ?thesis unfolding WrittenTraitBound written_bound_tokens.simps
    by (rule plain_path_tokens_known[OF valid])
next
  case (WrittenAppliedBound p fs ts)
  have form: "type_path_tree_valid tab (TypePathTree p fs)" using valid unfolding WrittenAppliedBound by simp
  show ?thesis unfolding WrittenAppliedBound written_bound_tokens.simps
    by (rule complete_type_path_tree_names[OF form])
next
  case WrittenLifetimeBound
  then show ?thesis using valid by (simp add: reference_lifetime_valid_def printed_token_names_known_def)
qed

lemma read_source_written_bound:
  assumes result: "read_bound fuel tab ts = Some b"
    and source: "list_all (source_token_valid tab) ts"
  shows "\<exists>f. written_bound_valid tab f \<and> written_bound_ast f = b"
proof (cases b)
  case (BTrait p args)
  have "\<exists>rest. read_path tab ts = Some (p,rest)"
  proof (cases ts)
    case Nil
    then show ?thesis using result unfolding BTrait read_bound_def by simp
  next
    case (Cons t more)
    show ?thesis
    proof (cases more)
      case Nil
      then show ?thesis using result unfolding Cons BTrait read_bound_def whole_def
        by (auto simp: map_option_eq_Some split: option.splits prod.splits list.splits)
    next
      case (Cons u tail)
      let ?read = "read_path tab ts \<bind> (\<lambda>(q,rem).
          case rem of [] \<Rightarrow> Some (BTrait q [])
          | _ \<Rightarrow> ty_open_angles rem \<bind> (\<lambda>(xs,fin).
              if fin = [] then map_option (BTrait q)
                 (ty_map_options (whole (read_type fuel tab)) (ty_csv xs)) else None))"
      have result: "?read = Some (BTrait p args)"
        using result unfolding BTrait read_bound_def by (simp only: \<open>ts = t # more\<close> Cons list.case)
      obtain q after where found: "read_path tab ts = Some (q,after)"
        using result by (cases "read_path tab ts"; auto split: prod.splits)
      have "p = q" using result unfolding found
        by (cases after; auto simp: Option.bind_eq_Some_conv map_option_eq_Some split: prod.splits if_splits)
      then show ?thesis using found by blast
    qed
  qed
  then obtain tail where read: "read_path tab ts = Some (p,tail)" by blast
  obtain f where f: "plain_path_valid tab f" "plain_type_ids f = p"
    and layout: "ts = plain_type_tokens f @ tail" using read_path_image[OF read source] by blast
  show ?thesis
  proof (cases "args = []")
    case True
    show ?thesis unfolding BTrait True using f by (intro exI[of _ "WrittenTraitBound f"]; simp)
  next
    case False
    have angle: "generic_args fuel tab (ty_sym ''::'' # tail) = Some (args,[])"
      using result False read unfolding BTrait read_bound_def generic_args_def
      by (cases ts; auto simp: whole_def Option.bind_eq_Some_conv map_option_eq_Some ty_sym_def
          split: list.splits if_splits option.splits prod.splits)
    have known: "list_all (source_token_valid tab) (ty_sym ''::'' # tail)"
      using source unfolding layout by (simp add: list_all_append source_token_valid_def ty_sym_def)
    obtain fs where args_form: "list_all (type_path_tree_valid tab) fs" "map (type_path_tree_ast tab) fs = args"
      using read_source_generic_path_arguments[OF angle known] by blast
    have nonempty: "fs \<noteq> []" using False args_form(2) by auto
    show ?thesis unfolding BTrait using f args_form nonempty
      by (intro exI[of _ "WrittenAppliedBound f fs args"]; simp)
  qed
next
  case (BLifetime a)
  have "\<exists>t. ts = [t]"
  proof (cases ts)
    case Nil
    then show ?thesis using result unfolding BLifetime read_bound_def by simp
  next
    case (Cons t more)
    show ?thesis
    proof (cases more)
      case Nil
      then show ?thesis unfolding Cons by blast
    next
      case (Cons u tail)
      let ?read = "read_path tab ts \<bind> (\<lambda>(q,rem).
          case rem of [] \<Rightarrow> Some (BTrait q [])
          | _ \<Rightarrow> ty_open_angles rem \<bind> (\<lambda>(xs,fin).
              if fin = [] then map_option (BTrait q)
                 (ty_map_options (whole (read_type fuel tab)) (ty_csv xs)) else None))"
      have read: "?read = Some (BLifetime a)"
        using result unfolding BLifetime read_bound_def by (simp only: \<open>ts = t # more\<close> Cons list.case)
      obtain q after where found: "read_path tab ts = Some (q,after)"
        using read by (cases "read_path tab ts"; auto split: prod.splits)
      show ?thesis using read unfolding found
        by (cases after; auto simp: Option.bind_eq_Some_conv map_option_eq_Some split: prod.splits if_splits)
    qed
  qed
  then obtain t where ts: "ts = [t]" by blast
  have read: "read_lifetime tab t = Some a"
    using result unfolding ts BLifetime read_bound_def by (auto simp: map_option_eq_Some split: option.splits)
  have tok: "source_token_valid tab t" using source unfolding ts by simp
  obtain s where "reference_lifetime_valid tab (Some (s,a))"
    by (rule read_source_lifetime[OF tok read])
  then show ?thesis unfolding BLifetime by (intro exI[of _ "WrittenLifetimeBound s a"]; simp)
qed

definition written_bound_list_tokens where
  "written_bound_list_tokens bs = join_tokens (ty_sym ''+'') (map written_bound_tokens bs)"

definition written_bound_list_text where
  "written_bound_list_text bs = text_join '' + '' (map written_bound_text bs)"

fun written_bound_list_steps where
  "written_bound_list_steps [] = 0"
| "written_bound_list_steps (b # bs) =
    (written_bound_steps b + (if bs = [] then 0 else 3 + written_bound_list_steps bs))"

private lemma written_bound_span:
  assumes sep: "sep \<notin> {''::'', ''<'', ''<<'', ''>'', ''>>'', ''!'', ''->'', ''&'', ''&&''}"
  shows "angle_span (ty_sym sep) 0 (written_bound_tokens f) = Some 0"
proof (cases f)
  case (WrittenTraitBound p)
  have span: "angle_span (ty_sym sep) 0 (complete_type_prefix_tokens (type_path_tree_prefix (TypePathTree p []))) = Some 0"
    by (rule complete_type_path_tree_span; use sep in auto)
  show ?thesis using span by (simp add: WrittenTraitBound complete_type_prefix_tokens_def type_path_prefix_def)
next
  case (WrittenAppliedBound p fs ts)
  show ?thesis unfolding WrittenAppliedBound written_bound_tokens.simps
    by (rule complete_type_path_tree_span; use sep in auto)
next
  case WrittenLifetimeBound
  then show ?thesis by (simp add: ty_sym_def)
qed

private lemma written_bound_opaque:
  "opaque_angle_chunk (ty_sym ''+'') 0 (written_bound_tokens f)"
  by (rule zero_angle_span_opaque[OF written_bound_span]; simp)

lemma written_bound_list_span:
  assumes sep: "sep \<notin> {''::'', ''<'', ''<<'', ''>'', ''>>'', ''!'', ''->'', ''&'', ''&&'', ''+''}"
  shows "angle_span (ty_sym sep) 0 (written_bound_list_tokens fs) = Some 0"
proof -
  have one: "angle_span (ty_sym sep) 0 (written_bound_tokens f) = Some 0" for f
    by (rule written_bound_span; use sep in auto)
  have plus: "angle_span (ty_sym sep) 0 (ty_sym ''+'' # ts) = angle_span (ty_sym sep) 0 ts" for ts
    using sep by (simp add: ty_sym_def)
  show ?thesis unfolding written_bound_list_tokens_def
    by (induction fs; simp only: list.map join_tokens.simps list.simps angle_span_append one
       Option.bind.simps plus angle_span.simps(1) split: if_splits; auto)
qed

lemma read_written_bound_list:
  assumes valid: "list_all (written_bound_valid tab) fs" and nonempty: "fs \<noteq> []"
    and fuel: "2 * weight (written_bound_list_tokens fs) \<le> n"
  shows "read_bounds n tab (written_bound_list_tokens fs) = Some (map written_bound_ast fs)"
proof -
  have ready: "list_all (opaque_angle_chunk (ty_sym ''+'') 0) (map written_bound_tokens fs)"
    by (simp add: list_all_iff written_bound_opaque)
  have parts: "ty_parts (ty_sym ''+'') (written_bound_list_tokens fs) = map written_bound_tokens fs"
    unfolding written_bound_list_tokens_def
    by (rule split_angle_joined_parts[OF ready]; use nonempty in \<open>simp_all add: ty_sym_def\<close>)
  have each: "list_all (\<lambda>f. read_bound n tab (written_bound_tokens f) = Some (written_bound_ast f)) fs"
    unfolding list_all_iff
  proof (intro ballI)
    fix f assume f: "f \<in> set fs"
    have member: "written_bound_tokens f \<in> set (map written_bound_tokens fs)" using f by simp
    have form: "written_bound_valid tab f" using valid f by (simp add: list_all_iff)
    have budget: "2 * weight (written_bound_tokens f) \<le> n"
      using weight_join_contains[OF member, of "ty_sym ''+''"] fuel unfolding written_bound_list_tokens_def by arith
    show "read_bound n tab (written_bound_tokens f) = Some (written_bound_ast f)"
      by (rule read_written_bound[OF form budget])
  qed
  show ?thesis unfolding read_bounds_def parts
    by (rule read_complete_list[where reader="read_bound n tab" and encode=written_bound_tokens
          and expected=written_bound_ast, OF each])
qed

lemma read_source_written_bound_list:
  assumes read: "read_bounds n tab ts = Some bs" and source: "list_all (source_token_valid tab) ts"
  shows "\<exists>fs. list_all (written_bound_valid tab) fs \<and> map written_bound_ast fs = bs"
proof -
  have parts: "list_all (list_all (source_token_valid tab)) (ty_parts (ty_sym ''+'') ts)"
    unfolding ty_parts_def by (rule ty_split_keeps_tokens[OF source]; simp)
  show ?thesis
    by (rule reader_list_images[OF read[unfolded read_bounds_def] parts];
        rule read_source_written_bound; assumption)
qed

fun bound_prefix where
  "bound_prefix (WrittenTraitBound p) = type_path_prefix p"
| "bound_prefix (WrittenAppliedBound p fs ts) = type_path_tree_prefix (TypePathTree p fs)"
| "bound_prefix (WrittenLifetimeBound s a) =
    \<lparr>type_prefix_text = CHR 0x27 # s, type_prefix_tokens = [Atom NameTok (CHR 0x27 # s)],
     type_prefix_steps = 1, type_closing_count = 0\<rparr>"

private lemma bound_prefix_layout:
  "complete_type_prefix_text (bound_prefix f) = written_bound_text f"
  "complete_type_prefix_tokens (bound_prefix f) = written_bound_tokens f"
  "complete_type_prefix_steps (bound_prefix f) = written_bound_steps f"
  by (cases f; simp add: complete_type_prefix_text_def complete_type_prefix_tokens_def
        complete_type_prefix_steps_def type_path_prefix_def)+

private lemma bound_prefix_lexes:
  assumes valid: "written_bound_valid tab f"
  shows "type_prefix_lexes (bound_prefix f)"
proof (cases f)
  case (WrittenTraitBound p)
  then show ?thesis using valid by (simp add: type_path_prefix_lexes)
next
  case (WrittenAppliedBound p fs ts)
  have form: "type_path_tree_valid tab (TypePathTree p fs)" using valid unfolding WrittenAppliedBound by simp
  show ?thesis unfolding WrittenAppliedBound bound_prefix.simps using type_path_tree_lexes[OF form] by blast
next
  case (WrittenLifetimeBound s l)
  have name: "printed_identifier s" using valid unfolding WrittenLifetimeBound
    by (simp add: reference_lifetime_valid_def)
  show ?thesis unfolding type_prefix_lexes_def
  proof (intro allI impI)
    fix n c rest a st
    assume c: "type_prefix_separator c"
    have edge: "\<not> lx_name_char c" "c \<noteq> CHR 0x27" "c \<noteq> CHR ''#''"
      using c by (auto simp: type_prefix_separator_def lx_name_char_def lx_name_start_def lx_digit_def)
    show "lx_scan (type_prefix_steps (bound_prefix f) + n) (type_prefix_text (bound_prefix f) @ c # rest) a st =
        lx_scan n (c # rest) (rev (type_prefix_tokens (bound_prefix f)) @ a) st"
      unfolding WrittenLifetimeBound using scan_lifetime_at_boundary[OF name edge, of n rest a st]
      by (simp add: add.assoc del: lx_scan.simps)
  qed
qed

fun bounds_prefix where
  "bounds_prefix [] = join_type_prefixes []"
| "bounds_prefix (b # bs) =
     (if bs = [] then bound_prefix b else
       (let tail = bounds_prefix bs in
         \<lparr>type_prefix_text = written_bound_text b @ '' + '' @ type_prefix_text tail,
          type_prefix_tokens = written_bound_tokens b @ ty_sym ''+'' # type_prefix_tokens tail,
          type_prefix_steps = written_bound_steps b + (3 + type_prefix_steps tail),
          type_closing_count = type_closing_count tail\<rparr>))"

lemma bounds_prefix_layout:
  "complete_type_prefix_text (bounds_prefix fs) = written_bound_list_text fs"
  "complete_type_prefix_tokens (bounds_prefix fs) = written_bound_list_tokens fs"
  "complete_type_prefix_steps (bounds_prefix fs) = written_bound_list_steps fs"
  by (induction fs; simp_all add: written_bound_list_text_def written_bound_list_tokens_def
      complete_type_prefix_text_def complete_type_prefix_tokens_def complete_type_prefix_steps_def
      Let_def append_assoc add.assoc bound_prefix_layout[unfolded complete_type_prefix_text_def
        complete_type_prefix_tokens_def complete_type_prefix_steps_def] split: if_splits)+

private lemma written_bound_start:
  assumes valid: "written_bound_valid tab f"
  obtains c cs where "written_bound_text f = c # cs" "\<not> lx_space c"
proof (cases f)
  case (WrittenTraitBound p)
  have path: "plain_path_valid tab p" using valid unfolding WrittenTraitBound by simp
  show thesis
  proof (cases p)
    case (PlainRelative ns)
    obtain s i more where ns: "ns = (s,i) # more"
      using path unfolding PlainRelative by (cases ns; auto)
    have name: "printed_identifier s" using path unfolding PlainRelative ns by simp
    obtain c cs where s: "s = c # cs" "\<not> lx_space c"
      using name by (cases s; auto simp: printed_identifier_def simple_identifier_def lx_name_start_def lx_space_def)
    have "written_bound_text f = c # (cs @ (if more = [] then [] else ''::'' @ text_join ''::'' (map fst more)))"
      unfolding WrittenTraitBound PlainRelative ns by (simp add: s)
    from that[OF this s(2)] show thesis .
  next
    case (PlainAbsolute r ns)
    show thesis by (rule that[of "CHR '':''" "CHR '':'' # text_join ''::'' (map fst ns)"];
      simp add: PlainAbsolute WrittenTraitBound lx_space_def)
  qed
next
  case (WrittenAppliedBound p fs ts)
  have form: "type_path_tree_valid tab (TypePathTree p fs)" using valid unfolding WrittenAppliedBound by simp
  show thesis unfolding WrittenAppliedBound written_bound_text.simps
    using type_path_tree_character_start[OF form] that[unfolded WrittenAppliedBound written_bound_text.simps] by blast
next
  case (WrittenLifetimeBound s l)
  show thesis by (rule that[of "CHR 0x27" s]; simp add: WrittenLifetimeBound lx_space_def)
qed

lemma written_bound_list_start:
  assumes valid: "list_all (written_bound_valid tab) fs" and nonempty: "fs \<noteq> []"
  obtains c cs where "written_bound_list_text fs = c # cs" "\<not> lx_space c"
proof -
  obtain f fs' where fs: "fs = f # fs'" using nonempty by (cases fs; auto)
  have f: "written_bound_valid tab f" using valid unfolding fs by simp
  obtain c cs where head: "written_bound_text f = c # cs" "\<not> lx_space c"
    by (rule written_bound_start[OF f])
  have "written_bound_list_text fs =
    c # (cs @ (if fs' = [] then [] else '' + '' @ written_bound_list_text fs'))"
    unfolding fs written_bound_list_text_def by (simp add: head(1))
  from that[OF this head(2)] show thesis .
qed

private lemma scan_bound_plus:
  assumes "\<not> lx_space c"
  shows "lx_scan (Suc (Suc (Suc n))) ('' + '' @ c # rest) a st =
      lx_scan n (c # rest) (ty_sym ''+'' # a) st"
proof -
  have plus: "lx_scan (Suc k) (CHR ''+'' # CHR '' '' # s) acc stk =
      lx_scan k (CHR '' '' # s) (ty_sym ''+'' # acc) stk" for k s acc stk
    by (subst lx_scan.simps; simp add: lx_next_def lx_space_def lx_name_start_def lx_digit_def
        lx_punctuation_def lx_delim_def ty_sym_def spelling_view_def Let_def del: lx_scan.simps)
  have c: "\<not> lx_space (CHR ''+'')" by (simp add: lx_space_def)
  show ?thesis by (simp only: append_Cons append_Nil scan_space[OF c] plus scan_space[OF assms])
qed

lemma bounds_prefix_start:
  assumes valid: "list_all (written_bound_valid tab) fs" and nonempty: "fs \<noteq> []"
  obtains c cs where "type_prefix_text (bounds_prefix fs) = c # cs" "\<not> lx_space c"
proof -
  obtain d ds where first: "written_bound_list_text fs = d # ds" "\<not> lx_space d"
    by (rule written_bound_list_start[OF valid nonempty])
  have all: "type_prefix_text (bounds_prefix fs) @ replicate (type_closing_count (bounds_prefix fs)) (CHR ''>'') = d # ds"
    by (simp only: complete_type_prefix_text_def[symmetric] bounds_prefix_layout first)
  show thesis
  proof (cases "type_prefix_text (bounds_prefix fs)")
    case (Cons c cs)
    then show thesis using all first(2) that by auto
  next
    case Nil
    obtain f more where fs: "fs = f # more" using nonempty by (cases fs; auto)
    have form: "written_bound_valid tab f" using valid unfolding fs by simp
    obtain c cs where hd: "written_bound_text f = c # cs" by (rule written_bound_start[OF form])
    have "type_prefix_text (bound_prefix f) \<noteq> []"
    proof (cases f)
      case (WrittenAppliedBound p xs ts)
      have tree: "type_path_tree_valid tab (TypePathTree p xs)" using form unfolding WrittenAppliedBound by simp
      show ?thesis using type_path_tree_lexes[OF tree] unfolding WrittenAppliedBound bound_prefix.simps
        by (auto simp: type_prefix_has_start_def)
    qed (use hd in \<open>auto simp: type_path_prefix_def\<close>)
    then show thesis using Nil unfolding fs by (simp add: hd Let_def split: if_splits)
  qed
qed

lemma scan_bounds_prefix:
  assumes valid: "list_all (written_bound_valid tab) fs" and sep: "type_prefix_separator c"
  shows "lx_scan (type_prefix_steps (bounds_prefix fs) + n) (type_prefix_text (bounds_prefix fs) @ c # rest) a st =
      lx_scan n (c # rest) (rev (type_prefix_tokens (bounds_prefix fs)) @ a) st"
  using valid
proof (induction fs arbitrary: a)
  case Nil
  show ?case by (simp del: lx_scan.simps)
next
  case (Cons f fs)
  have f: "written_bound_valid tab f" and fs: "list_all (written_bound_valid tab) fs" using Cons.prems by simp_all
  have lex: "type_prefix_lexes (bound_prefix f)" by (rule bound_prefix_lexes[OF f])
  show ?case
  proof (cases "fs = []")
    case True
    have eq: "bounds_prefix (f # fs) = bound_prefix f" by (simp add: True)
    show ?thesis using lex sep unfolding eq type_prefix_lexes_def by blast
  next
    case False
    let ?tail = "bounds_prefix fs"
    obtain d ds where starts: "type_prefix_text ?tail = d # ds" and d: "\<not> lx_space d"
      by (rule bounds_prefix_start[OF fs False])
    let ?rest = "type_prefix_text ?tail @ c # rest"
    let ?k = "type_prefix_steps ?tail + n"
    let ?acc = "rev (written_bound_tokens f) @ a"
    have space: "type_prefix_separator (CHR '' '')" "CHR '' '' \<noteq> CHR ''>''" by (simp_all add: type_prefix_separator_def)
    have head: "lx_scan (written_bound_steps f + (3 + ?k))
         (written_bound_text f @ '' + '' @ ?rest) a st =
         lx_scan (3 + ?k) ('' + '' @ ?rest) ?acc st"
      using scan_complete_type_prefix[OF lex space, of "3 + ?k" "''+ '' @ ?rest" a st]
      by (simp only: bound_prefix_layout append_assoc append_Cons append_Nil)
    have gap: "lx_scan (3 + ?k) ('' + '' @ ?rest) ?acc st =
        lx_scan ?k ?rest (ty_sym ''+'' # ?acc) st"
      unfolding starts using scan_bound_plus[OF d, of ?k "ds @ c # rest" ?acc st]
      by (simp only: append_Cons append_Nil; simp add: numeral_eq_Suc del: lx_scan.simps)
    have tail: "lx_scan ?k ?rest (ty_sym ''+'' # ?acc) st =
        lx_scan n (c # rest) (rev (type_prefix_tokens ?tail) @ ty_sym ''+'' # ?acc) st"
      by (rule Cons.IH[OF fs])
    show ?thesis using trans[OF head trans[OF gap tail]]
      by (simp add: False Let_def add.assoc append_assoc del: lx_scan.simps)
  qed
qed

lemma scan_written_bound_list:
  assumes valid: "list_all (written_bound_valid tab) fs"
    and sep: "type_prefix_separator c" "c \<noteq> CHR ''>''"
  shows "lx_scan (written_bound_list_steps fs + n) (written_bound_list_text fs @ c # rest) a st =
      lx_scan n (c # rest) (rev (written_bound_list_tokens fs) @ a) st"
proof -
  have lex: "type_prefix_lexes (bounds_prefix fs)"
    unfolding type_prefix_lexes_def by (intro allI impI; rule scan_bounds_prefix[OF valid]; assumption)
  show ?thesis using scan_complete_type_prefix[OF lex sep, of n rest a st] unfolding bounds_prefix_layout .
qed

lemma written_bound_list_names:
  assumes "list_all (written_bound_valid tab) fs"
  shows "printed_token_names_known tab (written_bound_list_tokens fs)"
  using assms
proof (induction fs)
  case Nil
  show ?case by (simp add: written_bound_list_tokens_def printed_token_names_known_def)
next
  case (Cons f fs)
  have "written_bound_valid tab f" "list_all (written_bound_valid tab) fs" using Cons.prems by simp_all
  from written_bound_names[OF this(1)] Cons.IH[OF this(2)] show ?case
    by (cases fs; simp add: written_bound_list_tokens_def printed_token_names_known_def list_all_append ty_sym_def)
qed

lemma print_written_bound_list:
  assumes "list_all (written_bound_valid tab) fs"
  shows "bounds_text tab (map written_bound_ast fs) = written_bound_list_text fs"
proof -
  have each: "map (bound_text tab \<circ> written_bound_ast) fs = map written_bound_text fs"
    using assms by (intro map_cong[OF refl]; auto simp: list_all_iff intro: print_written_bound)
  show ?thesis unfolding bounds_text_def written_bound_list_text_def map_map each ..
qed

private lemma written_bound_width:
  assumes valid: "written_bound_valid tab f"
  shows "written_bound_steps f \<le> length (written_bound_text f)"
proof (cases f)
  case (WrittenTraitBound p)
  have path: "plain_path_valid tab p" using valid unfolding WrittenTraitBound by simp
  show ?thesis unfolding WrittenTraitBound written_bound_steps.simps written_bound_text.simps
  proof (cases p)
    case (PlainRelative ns)
    have "list_all (\<lambda>e. printed_identifier (fst e)) ns" using path unfolding PlainRelative by simp
    from relative_path_fuel[OF this] show "plain_type_steps p \<le> length (plain_type_text p)" unfolding PlainRelative by simp
  next
    case (PlainAbsolute r ns)
    have "list_all (\<lambda>e. printed_identifier (fst e)) ns" using path unfolding PlainAbsolute by simp
    from relative_path_fuel[OF this] show "plain_type_steps p \<le> length (plain_type_text p)" unfolding PlainAbsolute by (simp; arith)
  qed
next
  case (WrittenAppliedBound p fs ts)
  have form: "type_path_tree_valid tab (TypePathTree p fs)" using valid unfolding WrittenAppliedBound by simp
  show ?thesis unfolding WrittenAppliedBound written_bound_steps.simps written_bound_text.simps
    by (rule complete_type_path_tree_width[OF form])
next
  case WrittenLifetimeBound
  then show ?thesis by simp
qed

lemma bounds_prefix_width:
  assumes valid: "list_all (written_bound_valid tab) fs"
  shows "type_prefix_steps (bounds_prefix fs) \<le> length (type_prefix_text (bounds_prefix fs))"
  using valid
proof (induction fs)
  case Nil
  show ?case by simp
next
  case (Cons f fs)
  have f: "written_bound_valid tab f" and fs: "list_all (written_bound_valid tab) fs" using Cons.prems by simp_all
  have start: "type_prefix_steps (bound_prefix f) \<le> length (type_prefix_text (bound_prefix f))"
  proof (cases f)
    case (WrittenAppliedBound p xs ts)
    have tree: "type_path_tree_valid tab (TypePathTree p xs)" using f unfolding WrittenAppliedBound by simp
    show ?thesis unfolding WrittenAppliedBound bound_prefix.simps by (rule type_path_tree_width[OF tree])
  qed (use written_bound_width[OF f] in \<open>auto simp: type_path_prefix_def\<close>)
  show ?case using start written_bound_width[OF f] Cons.IH[OF fs]
    by (cases "fs = []"; simp add: Let_def; arith)
qed

lemma written_bound_list_width:
  assumes valid: "list_all (written_bound_valid tab) fs"
  shows "written_bound_list_steps fs \<le> length (written_bound_list_text fs)"
  using valid
proof (induction fs)
  case Nil
  show ?case by (simp add: written_bound_list_text_def)
next
  case (Cons f fs)
  have "written_bound_valid tab f" "list_all (written_bound_valid tab) fs" using Cons.prems by simp_all
  from written_bound_width[OF this(1)] Cons.IH[OF this(2)] show ?case
    by (cases fs; simp add: written_bound_list_text_def; arith)
qed

end

end
