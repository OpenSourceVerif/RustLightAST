theory Roundtrip_Generic_Types
  imports Roundtrip_Generic_Type_Lexer Roundtrip_Reference_Rules
begin

datatype type_path_tree = TypePathTree plain_type_path "type_path_tree list"

context begin

primrec type_path_tree_ast where
  "type_path_tree_ast tab (TypePathTree p ts) =
    path_type tab (plain_type_ids p) (map (type_path_tree_ast tab) ts)"

primrec type_path_tree_prefix where
  "type_path_tree_prefix (TypePathTree p ts) =
    (if ts = [] then type_path_prefix p else generic_type_path_prefix p (map type_path_tree_prefix ts))"

primrec type_path_tree_valid where
  "type_path_tree_valid tab (TypePathTree p ts) =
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

lemma type_path_tree_lexes:
  assumes "type_path_tree_valid tab f"
  shows "type_prefix_lexes (type_path_tree_prefix f) \<and> type_prefix_has_start (type_path_tree_prefix f)"
  using assms
proof (induction f)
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

lemma print_type_path_tree:
  assumes "type_path_tree_valid tab f"
  shows "type_text tab (type_path_tree_ast tab f) = complete_type_prefix_text (type_path_tree_prefix f)"
  using assms
proof (induction f)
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

lemma normalized_tree_parts:
  assumes "type_path_tree_valid tab f"
  shows "normalized_tree_tokens f \<noteq> [] \<and> balanced_angles (normalized_tree_tokens f) \<and>
    opaque_angle_chunk (ty_sym '','') 0 (normalized_tree_tokens f)"
  using assms
proof (induction f)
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
  "type_path_tree_depth (TypePathTree p ts) = Suc (fold max (map type_path_tree_depth ts) 0)"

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

lemma read_normalized_type_path_tree:
  assumes "type_path_tree_valid tab f" "type_path_tree_depth f \<le> fuel"
  shows "whole (read_type fuel tab) (normalized_tree_tokens f) = Some (type_path_tree_ast tab f)"
  using assms
proof (induction f arbitrary: fuel)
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

private lemma read_path_before_angle:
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
proof -
  obtain p ts where shape: "f = TypePathTree p ts" by (cases f)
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

fun source_type_path_tree where
  "source_type_path_tree (TyAdt p ts) = list_all source_type_path_tree ts"
| "source_type_path_tree (TyContainer p c t) = source_type_path_tree t"
| "source_type_path_tree TyBool = True"
| "source_type_path_tree (TyInt t) = True"
| "source_type_path_tree TyBigInt = True"
| "source_type_path_tree TyStr = True"
| "source_type_path_tree TySelf = True"
| "source_type_path_tree _ = False"

private lemma path_type_args_supported:
  assumes "source_type_path_tree (path_type tab ids args)"
  shows "list_all source_type_path_tree args"
  using assms by (cases args; auto simp: path_type_def named_type_def qualified_type_def Let_def
       split: list.splits if_splits option.splits)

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

private lemma source_path_tree_dispatch:
  assumes read: "read_type (Suc n) tab tokens = Some (t,rest)"
    and source: "list_all (source_token_valid tab) tokens" and supported: "source_type_path_tree t"
  shows "qualified_path_type_reader n tab tokens = Some (t,rest) \<or>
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
      have dyn_excludes_shape:
        "(case xs of Atom NameTok f # Group Round args # more \<Rightarrow>
          if f = ''Fn'' then ty_map_options (whole (read_type n tab)) (ty_csv args) \<bind>
             (\<lambda>params. if ty_starts (ty_sym ''->'') more
               then map_option (\<lambda>(t,r). (TyDynFn params t,r)) (read_type n tab (tl more))
               else Some (TyDynFn params TyUnit,more))
          else None | _ \<Rightarrow> None) = Some (t,rest) \<Longrightarrow> False"
        using supported
        by (cases xs; auto simp: map_option_eq_Some Option.bind_eq_Some_conv
             split: list.splits lexeme.splits lex_kind.splits delim.splits prod.splits if_splits)
      have names: "word \<noteq> ''_''" "word \<noteq> ''dyn''"
        using read supported dyn_excludes_shape unfolding tokens Atom NameTok
        by (subst (asm) read_type.simps(2); auto del: read_type.simps)+
      have parsed: "qualified_path_type_reader n tab tokens = Some (t,rest)"
        using read unfolding tokens Atom NameTok
        by (subst (asm) read_type.simps(2); simp only: list.case lexeme.case lex_kind.case names if_False)
      show ?thesis using parsed by blast
    next
      case PunctTok
      have parsed: "qualified_path_type_reader n tab tokens = Some (t,rest)"
        using read supported unfolding tokens Atom PunctTok
        apply (subst (asm) read_type.simps(2))
        by (auto simp: Let_def apfst_def map_option_eq_Some split: list.splits lexeme.splits option.splits prod.splits if_splits)
      show ?thesis using parsed by blast
    qed (use read in \<open>simp_all only: tokens Atom read_type.simps list.case lexeme.case lex_kind.case option.distinct\<close>)
  next
    case (Group delim body)
    have round: "delim = Round"
      using read supported unfolding tokens Group
      apply (subst (asm) read_type.simps(2))
      by (cases delim; auto simp: map_option_eq_Some Option.bind_eq_Some_conv
          split: list.splits lexeme.splits lex_kind.splits prod.splits if_splits)
    obtain components where components: "ty_map_options (whole (read_type n tab)) (ty_csv body) = Some components"
      and rest: "rest = xs"
      and kind: "(case components of [] \<Rightarrow> TyUnit | [u] \<Rightarrow> if ty_parts (ty_sym '','') body = [body] then u else TyTuple [u]
            | _ \<Rightarrow> TyTuple components) = t"
      using read unfolding tokens Group round by (subst (asm) read_type.simps(2); auto simp: map_option_eq_Some)
    have singleton: "components = [t]" using kind supported by (cases components; auto split: list.splits if_splits)
    have map_length: "ty_map_options f xs = Some ys \<Longrightarrow> length xs = length ys" for f xs ys
      by (induction xs arbitrary: ys; auto simp: map_option_eq_Some split: option.splits)
    have len: "length (ty_csv body) = 1" using map_length[OF components] by (simp add: singleton)
    obtain inner where chunk: "ty_csv body = [inner]" using len by (cases "ty_csv body"; auto)
    have result: "whole (read_type n tab) inner = Some t"
      using components unfolding singleton chunk by (cases "whole (read_type n tab) inner"; simp)
    have parsed: "read_type n tab inner = Some (t,[])"
      using result unfolding whole_def[of "read_type n tab" inner]
      by (cases "read_type n tab inner"; auto split: prod.splits list.splits)
    have body: "list_all (source_token_valid tab) body" and rest_ok: "list_all (source_token_valid tab) rest"
      using source unfolding tokens Group rest by (simp_all add: source_token_valid_def list_all_iff)
    have good: "list_all (source_token_valid tab) inner" using ty_csv_keeps_tokens[OF body] unfolding chunk by simp
    show ?thesis using parsed good rest_ok by blast
  qed
qed

lemma read_source_generic_path_tree:
  assumes read: "read_type n tab tokens = Some (t,rest)"
    and source: "list_all (source_token_valid tab) tokens" and t: "source_type_path_tree t"
  shows "\<exists>f. type_path_tree_valid tab f \<and> type_path_tree_ast tab f = t \<and> list_all (source_token_valid tab) rest"
  using read source t
proof (induction n arbitrary: tokens t rest)
  case 0
  then show ?case by simp
next
  case (Suc n)
  from source_path_tree_dispatch[OF Suc.prems] show ?case
  proof (elim disjE exE conjE)
    assume read: "qualified_path_type_reader n tab tokens = Some (t,rest)"
    obtain p args chunks where p: "plain_path_valid tab p"
      and t: "t = path_type tab (plain_type_ids p) args"
      and chunks: "ty_map_options (whole (read_type n tab)) chunks = Some args"
      "list_all (list_all (source_token_valid tab)) chunks"
      and rest: "list_all (source_token_valid tab) rest"
      by (rule source_path_type_decomposition[OF read Suc.prems(2)])
    have args: "list_all source_type_path_tree args"
      by (rule path_type_args_supported[OF Suc.prems(3)[unfolded t]])
    have children: "\<exists>fs. list_all (type_path_tree_valid tab) fs \<and> map (type_path_tree_ast tab) fs = args"
      using chunks args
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
      have supported: "source_type_path_tree arg" "list_all source_type_path_tree args'"
        using Cons.prems(3) unfolding args by simp_all
      have source: "list_all (source_token_valid tab) chunk"
        "list_all (list_all (source_token_valid tab)) chunks" using Cons.prems(2) by simp_all
      obtain f where f: "type_path_tree_valid tab f" "type_path_tree_ast tab f = arg"
        using Suc.IH[OF read source(1) supported(1)] by blast
      obtain fs where fs: "list_all (type_path_tree_valid tab) fs" "map (type_path_tree_ast tab) fs = args'"
        using Cons.IH[OF tail source(2) supported(2)] by blast
      show ?case using f fs by (intro exI[of _ "f # fs"]; simp add: args)
    qed
    obtain fs where fs: "list_all (type_path_tree_valid tab) fs" "map (type_path_tree_ast tab) fs = args"
      using children by blast
    show ?thesis using fs p rest source_plain_path_layout[OF p]
      by (intro exI[of _ "TypePathTree p fs"]; simp add: t)
  next
    fix inner
    assume read: "read_type n tab inner = Some (t,[])"
      and source: "list_all (source_token_valid tab) inner" and rest: "list_all (source_token_valid tab) rest"
    show ?thesis using Suc.IH[OF read source Suc.prems(3)] rest by blast
  qed
qed

lemma closing_angle_count_bound:
  "length (closing_angle_tokens n) \<le> n"
  by (induction n rule: closing_angle_tokens.induct; simp)

private lemma joined_type_prefix_weight:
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

private lemma plain_path_tokens_nonempty':
  "plain_path_valid tab p \<Longrightarrow> plain_type_tokens p \<noteq> []"
proof -
  have written: "written_path_tokens ns = [] \<longleftrightarrow> ns = []" for ns
    by (cases ns; simp split: prod.splits)
  assume "plain_path_valid tab p"
  then show "plain_type_tokens p \<noteq> []" by (cases p; simp add: written)
qed

lemma type_path_tree_weight:
  assumes "type_path_tree_valid tab f"
  shows "type_path_tree_depth f \<le> weight (type_prefix_tokens (type_path_tree_prefix f))"
  using assms
proof (induction f)
  case (TypePathTree p ts)
  have path: "plain_path_valid tab p" and args: "list_all (type_path_tree_valid tab) ts"
    using TypePathTree.prems by simp_all
  show ?case
  proof (cases "ts = []")
    case True
    have nz: "plain_type_tokens p \<noteq> []" by (rule plain_path_tokens_nonempty'[OF path])
    have "1 \<le> weight (plain_type_tokens p)"
    proof -
      obtain x xs where "plain_type_tokens p = x # xs" using nz by (cases "plain_type_tokens p"; auto)
      then show ?thesis by (cases x; simp add: group_token_count)
    qed
    then show ?thesis unfolding True by (simp add: type_path_prefix_def)
  next
    case False
    let ?bound = "weight (type_prefix_tokens (join_type_prefixes (map type_path_tree_prefix ts)))"
    have small: "type_path_tree_depth child \<le> ?bound" if child: "child \<in> set ts" for child
    proof -
      have valid: "type_path_tree_valid tab child" using args child by (simp add: list_all_iff)
      have mem: "type_path_tree_prefix child \<in> set (map type_path_tree_prefix ts)" using child by simp
      show ?thesis by (rule order_trans[OF TypePathTree.IH[OF child valid] joined_type_prefix_weight[OF mem]])
    qed
    have depth: "fold max (map type_path_tree_depth ts) 0 \<le> ?bound"
      by (rule max_depth_under_weight; simp add: list_all_iff small)
    have shape: "weight (type_prefix_tokens (type_path_tree_prefix (TypePathTree p ts))) =
        weight (plain_type_tokens p) + (1 + ?bound)"
      by (simp only: type_path_tree_prefix.simps False if_False generic_type_path_prefix_def Let_def
           printed_type_prefix.select_convs weight_append weight_nil_cons ty_sym_def ty_node_count.simps)
    show ?thesis using depth unfolding shape type_path_tree_depth.simps by arith
  qed
qed

lemma complete_type_path_tree_weight:
  assumes "type_path_tree_valid tab f"
  shows "type_path_tree_depth f \<le> weight (complete_type_prefix_tokens (type_path_tree_prefix f))"
  using type_path_tree_weight[OF assms] unfolding complete_type_prefix_tokens_def weight_append by arith

private lemma joined_type_prefix_width:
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

lemma type_path_tree_width:
  assumes "type_path_tree_valid tab f"
  shows "type_prefix_steps (type_path_tree_prefix f) \<le> length (type_prefix_text (type_path_tree_prefix f))"
  using assms
proof (induction f)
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

private lemma complete_type_prefix_known:
  "printed_token_names_known tab (type_prefix_tokens f) \<Longrightarrow>
    printed_token_names_known tab (complete_type_prefix_tokens f)"
  using closing_tokens_have_no_names
  by (simp add: complete_type_prefix_tokens_def printed_token_names_known_def list_all_append)

private lemma joined_type_prefix_names:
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

lemma type_path_tree_names:
  assumes "type_path_tree_valid tab f"
  shows "printed_token_names_known tab (type_prefix_tokens (type_path_tree_prefix f))"
  using assms
proof (induction f)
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

lemma zero_angle_span_balanced:
  assumes "angle_span sep 0 ts = Some 0"
  shows "balanced_angles ts"
proof (unfold balanced_angles_def; intro allI)
  fix n a rest
  have trace: "angle_span sep n ts = Some n" using angle_span_shift[OF assms, of n] by simp
  have traverse: "ty_take_angles start a (ys @ rest) = ty_take_angles finish (rev ys @ a) rest"
    if "angle_span sep start ys = Some finish" for ys start finish a
    using that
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
  show "ty_take_angles n a (ts @ rest) = ty_take_angles n (rev ts @ a) rest"
    by (rule traverse[OF trace])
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
  assumes "sep \<noteq> ''::''" "sep \<noteq> ''<''" "sep \<noteq> ''<<''" "sep \<noteq> ''>''" "sep \<noteq> ''>>''"
  shows "angle_span (ty_sym sep) 0 (normalized_tree_tokens f) = Some 0"
proof (induction f)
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
  assumes "sep \<noteq> ''::''" "sep \<noteq> ''<''" "sep \<noteq> ''<<''" "sep \<noteq> ''>''" "sep \<noteq> ''>>''"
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

lemma empty_angle_chunk [simp]: "opaque_angle_chunk sep n []"
  unfolding opaque_angle_chunk_def by simp

lemma no_separator_punct_in_path_tree:
  assumes "sep \<notin> {''::'', ''<'', ''>'', ''>>'', '',''}"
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
    case (TypePathTree p ts)
    have known: "list_all (\<lambda>f. ty_sym sep \<notin> set (type_prefix_tokens f)) (map type_path_tree_prefix ts)"
      using TypePathTree.IH by (simp add: list_all_iff)
    show ?case using path[of p] join[OF known] assms
      by (cases "ts = []"; simp add: type_path_prefix_def generic_type_path_prefix_def Let_def ty_sym_def)
  qed
  then show ?thesis using closes unfolding complete_type_prefix_tokens_def by simp
qed

lemma path_tree_type_cost:
  "reference_type_cost (complete_type_prefix_tokens (type_path_tree_prefix f)) =
    2 * weight (complete_type_prefix_tokens (type_path_tree_prefix f))"
proof -
  let ?ts = "complete_type_prefix_tokens (type_path_tree_prefix f)"
  have invariant: "ty_sym ''&'' \<notin> set ts \<Longrightarrow> reference_type_cost ts = 2 * weight ts" for ts
    by (induction ts; auto simp: add_mult_distrib2)
  have "ty_sym ''&'' \<notin> set ?ts" by (rule no_separator_punct_in_path_tree; simp)
  then show ?thesis by (rule invariant)
qed

lemma complete_path_tree_nonempty:
  assumes "type_path_tree_valid tab f"
  shows "complete_type_prefix_tokens (type_path_tree_prefix f) \<noteq> []"
  using complete_type_path_tree_weight[OF assms] by (cases f; auto)

lemma type_path_tree_character_start:
  assumes "type_path_tree_valid tab f"
  obtains c cs where "complete_type_prefix_text (type_path_tree_prefix f) = c # cs"
    "\<not> lx_space c" "c \<noteq> CHR ''&''" "c \<noteq> CHR ''=''"
proof -
  obtain p ts where f: "f = TypePathTree p ts" by (cases f)
  have good: "plain_path_valid tab p" using assms unfolding f by simp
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

lemma type_path_tree_reference_target:
  assumes "type_path_tree_valid tab f"
  shows "starts_reference_target tab (complete_type_prefix_tokens (type_path_tree_prefix f) @ rest)"
proof -
  obtain p ts where f: "f = TypePathTree p ts" by (cases f)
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

lemma type_path_tree_token_front:
  assumes "type_path_tree_valid tab f"
  obtains first rest where "complete_type_prefix_tokens (type_path_tree_prefix f) = first # rest"
    "first = ty_sym ''::'' \<or> (\<exists>s. first = Atom NameTok s \<and> ty_ident s)"
proof -
  obtain p ts where f: "f = TypePathTree p ts" by (cases f)
  have p: "plain_path_valid tab p" using assms unfolding f by simp
  obtain first rest where base: "plain_type_tokens p = first # rest"
    and head: "first = ty_sym ''::'' \<or> (\<exists>s. first = Atom NameTok s \<and> ty_ident s)"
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

end

end
