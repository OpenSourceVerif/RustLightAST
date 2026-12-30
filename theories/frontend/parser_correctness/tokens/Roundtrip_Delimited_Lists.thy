theory Roundtrip_Delimited_Lists
  imports RustLight_Syntax.Parser
begin

context begin

definition weight :: "lexeme list \<Rightarrow> nat" where
  "weight ts = ty_sum (map ty_node_count ts)"

lemma weight_nil_cons [simp]:
  "weight [] = 0"
  "weight (t # ts) = ty_node_count t + weight ts"
  by (simp_all add: weight_def)

lemma group_token_count:
  "ty_node_count (Group d ts) = Suc (weight ts)"
  by (simp add: weight_def)

lemma weight_append [simp]: "weight (ts @ us) = weight ts + weight us"
  by (induction ts; simp add: add.assoc)

definition flat_chunk where
  "flat_chunk sep = list_all (\<lambda>t. ty_angle_delta t = (0,0) \<and> \<not> ty_same_atom t sep)"

fun join_tokens where
  "join_tokens sep [] = []"
| "join_tokens sep (ts # tss) = ts @ (if tss = [] then [] else sep # join_tokens sep tss)"

lemma weight_join_contains:
  assumes "chunk \<in> set chunks"
  shows "weight chunk \<le> weight (join_tokens sep chunks)"
  using assms
proof (induction chunks)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  show ?case
  proof (cases "chunk = x")
    case True
    then show ?thesis by (cases xs; simp)
  next
    case False
    have member: "chunk \<in> set xs" using Cons.prems False by simp
    have nonempty: "xs \<noteq> []" using member by auto
    show ?thesis using Cons.IH[OF member] nonempty by simp
  qed
qed

private lemma consume_flat_chunk:
  assumes "flat_chunk sep ts"
  shows "ty_split_aux sep 0 a (ts @ rest) = ty_split_aux sep 0 (rev ts @ a) rest"
  using assms
  by (induction ts arbitrary: a; simp add: flat_chunk_def Let_def)

definition tuple_argument_tokens where
  "tuple_argument_tokens tss = join_tokens (ty_sym '','') tss @
     (if length tss = 1 then [ty_sym '',''] else [])"


lemma parts_of_joined_tokens:
  assumes sep: "ty_same_atom sep sep"
    and chunks: "list_all (flat_chunk sep) tss"
    and nonempty: "tss \<noteq> []"
  shows "ty_parts sep (join_tokens sep tss) = tss"
  using nonempty chunks
proof (induction tss)
  case Nil
  then show ?case by simp
next
  case (Cons ts tss)
  have flat: "flat_chunk sep ts" and rest: "list_all (flat_chunk sep) tss" using Cons.prems(2) by simp_all
  show ?case
  proof (cases "tss = []")
    case True
    then show ?thesis
      by (simp add: ty_parts_def consume_flat_chunk[OF flat, of "[]" "[]", simplified append_Nil2])
  next
    case False
    have read: "ty_parts sep (join_tokens sep tss) = tss"
      by (rule Cons.IH[OF False rest])
    have step: "ty_split_aux sep 0 [] (join_tokens sep (ts # tss)) =
        ts # ty_split_aux sep 0 [] (join_tokens sep tss)"
      using False sep
      by (simp add: consume_flat_chunk[OF flat])
    show ?thesis using step read unfolding ty_parts_def by simp
  qed
qed

lemma csv_of_joined_tokens:
  assumes "list_all (\<lambda>ts. ts \<noteq> [] \<and> flat_chunk (ty_sym '','') ts) tss"
  shows "ty_csv (join_tokens (ty_sym '','') tss) = tss"
proof (cases "tss = []")
  case True
  then show ?thesis by (simp add: ty_csv_def ty_parts_def)
next
  case False
  have flat: "list_all (flat_chunk (ty_sym '','')) tss"
    using assms by (simp add: list_all_iff)
  have "ty_parts (ty_sym '','') (join_tokens (ty_sym '','') tss) = tss"
    by (rule parts_of_joined_tokens[OF _ flat False]; simp add: ty_sym_def)
  moreover have "last tss \<noteq> []"
    using assms False last_in_set by (auto simp: list_all_iff)
  ultimately show ?thesis by (simp add: ty_csv_def)
qed

lemma read_complete_list:
  assumes "list_all (\<lambda>x. reader (encode x) = Some (expected x)) xs"
  shows "ty_map_options reader (map encode xs) = Some (map expected xs)"
  using assms by (induction xs) simp_all

end

end
