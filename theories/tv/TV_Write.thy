theory TV_Write
  imports TV_Place_Rel
begin

section \<open>Projection and update of the same field or a disjoint sibling\<close>

lemma index_injective:
  "index_value i = index_value j \<Longrightarrow> i = j"
  apply (drule arg_cong[where f="\<lambda>n. of_nat n :: 64 word"])
  by (cases i; cases j) (simp add: index_value_def)

lemma named_update:
  "map_of fs a = Some x \<Longrightarrow>
    map_of (map (\<lambda>(k,u). (k,if k = a then y else u)) fs) a = Some y"
  by (induction fs) (auto split: prod.splits if_splits)

lemma named_other:
  "a \<noteq> b \<Longrightarrow> map_of (map (\<lambda>(k,u). (k,if k = a then y else u)) fs) b = map_of fs b"
  by (induction fs) (auto split: prod.splits if_splits)

lemma field_update:
  "field_value v f = Some x \<Longrightarrow> field_value (replace_field v f y) f = Some y"
  by (cases v; cases f) (auto simp: at_index_def split: if_splits intro: named_update)

lemma field_other:
  "f \<noteq> g \<Longrightarrow> field_value (replace_field v f y) g = field_value v g"
  by (cases v; cases f; cases g; auto simp: at_index_def intro: named_other; metis index_injective nth_list_update_neq)

lemma option_success:
  "Option.bind z f = Some y \<longleftrightarrow> (\<exists>x. z = Some x \<and> f x = Some y)"
  by (cases z) auto

lemma update_exists:
  "project_value ps v = Some x \<Longrightarrow> \<exists>u. replace_at ps v y = Some u"
  by (induction ps arbitrary: v) (auto simp: option_success)

lemma project_update:
  "replace_at ps v y = Some u \<Longrightarrow> project_value ps u = Some y"
proof (induction ps arbitrary: v u)
  case Nil then show ?case by simp
next
  case (Cons f fs)
  then obtain w w' where a: "field_value v f = Some w" "replace_at fs w y = Some w'"
    "u = replace_field v f w'" by (auto simp: option_success)
  show ?case by (simp add: a(3) field_update[OF a(1)] Cons.IH[OF a(2)])
qed

lemma project_other:
  assumes upd: "replace_at ps v y = Some u"
    and sep: "\<not> overlaps (Place a ps) (Place a qs)"
  shows "project_value qs u = project_value qs v"
  using upd sep
proof (induction ps arbitrary: qs u v)
  case Nil then show ?case by auto
next
  case (Cons f fs)
  obtain w w' where a: "field_value v f = Some w" "replace_at fs w y = Some w'"
    "u = replace_field v f w'" using Cons.prems(1) by (auto simp: option_success)
  obtain g gs where qs: "qs = g # gs" using Cons.prems(2) by (cases qs) auto
  show ?case
  proof (cases "f = g")
    case True
    have "\<not> overlaps (Place a fs) (Place a gs)" using Cons.prems(2) by (simp add: qs True)
    from Cons.IH[OF a(2) this] show ?thesis
      by (simp add: qs True[symmetric] a(3) field_update[OF a(1)] a(1))
  next
    case False then show ?thesis by (simp add: qs a(3) field_other)
  qed
qed

lemma slot_roundtrip[simp]: "slot_value (value_slot v) = Some v"
  by (cases v) simp_all

lemma box_roundtrip[simp]: "heap_value (value_box v) = Some v"
  by (cases v) simp_all

lemma box_count[simp]: "cell_count (Some (value_box v)) = 0"
  by (cases v) simp_all

lemma replace_root_count:
  "replace_root s a y = Some t \<Longrightarrow> strong_count t h = strong_count s h"
  by (cases a) (auto simp: strong_count_def nth_list_update split: if_splits)

lemma updated_root:
  "replace_root s a y = Some t \<Longrightarrow> root_value t a = Some y"
  by (cases a) (auto split: if_splits)

lemma other_root:
  "replace_root s a y = Some t \<Longrightarrow> a \<noteq> b \<Longrightarrow> root_value t b = root_value s b"
  by (cases a; cases b) (auto simp: nth_list_update split: if_splits)

lemma replace_root_extends:
  "replace_root s a y = Some t \<Longrightarrow> mem_extends s t"
  by (cases a) (auto simp: mem_extends_def split: if_splits)

lemma observed_value:
  "observes s (Place a ps) = ResVal v \<longleftrightarrow>
    (Option.bind (root_value s a) (project_value ps) = Some v \<and> intact v)"
  by (cases "Option.bind (root_value s a) (project_value ps)")
      (auto simp: observes_def read_place_def bind_v_def pure_v_def emit_def split: if_splits)

lemma observations_equal:
  assumes "Option.bind (root_value s a) (project_value qs) =
           Option.bind (root_value t a) (project_value qs)"
  shows "observes s (Place a qs) = observes t (Place a qs)"
  unfolding observes_def read_place_def bind_v_def
  by (cases "Option.bind (root_value t a) (project_value qs)")
     (simp_all add: assms pure_v_def emit_def split: if_splits)

definition writes_only where
  "writes_only p s t \<longleftrightarrow> mem_extends s t \<and>
    (\<forall>h. strong_count t h = strong_count s h) \<and>
    (\<forall>q. \<not> overlaps p q \<longrightarrow> (\<exists>w. observes s q = ResVal w) \<longrightarrow> observes t q = observes s q)"

text \<open>Writing an intact value can also initialize a moved field. The old
  value need not be readable. Any permission to read is a separate premise
  of a read-modify-write operation.\<close>

lemma raw_write_effect:
  assumes access: "writable s p"
  obtains t where "execute (write_place p y) s = (ResVal (),t)"
    "execute (peek_place p) t = (ResVal y,t)" "writes_only p s t"
proof -
  obtain a ps where p: "p = Place a ps" by (cases p) auto
  have allowed: "writable_root s a" using access by (simp add: p)
  obtain v x where root: "root_value s a = Some v" and proj: "project_value ps v = Some x"
    using access unfolding p by (cases "root_value s a") (auto split: option.splits)
  obtain u where update: "replace_at ps v y = Some u" using update_exists[OF proj] by blast
  obtain t where store: "replace_root s a u = Some t"
    using allowed replace_root_iff[of s a u] by blast
  have wr: "execute (write_place p y) s = (ResVal (),t)"
    by (simp add: p root update store)
  have result: "execute (peek_place p) t = (ResVal y,t)"
    by (simp add: p updated_root[OF store] project_update[OF update] pure_v_def emit_def)
  have same: "observes t q = observes s q" if sep: "\<not> overlaps p q" for q
  proof -
    obtain b qs where q: "q = Place b qs" by (cases q) auto
    show ?thesis
    proof (cases "a = b")
      case True
      have disj: "\<not> overlaps (Place a ps) (Place a qs)" using sep by (simp add: p q True)
      show ?thesis unfolding q True[symmetric]
        by (rule observations_equal) (simp add: updated_root[OF store] root project_other[OF update disj])
    next
      case False show ?thesis unfolding q by (rule observes_root_cong[OF other_root[OF store False]])
    qed
  qed
  have "mem_extends s t" by (rule replace_root_extends[OF store])
  with same replace_root_count[OF store] have "writes_only p s t" unfolding writes_only_def by blast
  then show thesis by (rule that[OF wr result])
qed

lemma write_effect:
  assumes access: "writable s p" and ok: "intact y"
  obtains t where "execute (write_place p y) s = (ResVal (),t)"
    "observes t p = ResVal y" "writes_only p s t"
proof -
  obtain t where w: "execute (write_place p y) s = (ResVal (),t)"
    "execute (peek_place p) t = (ResVal y,t)" "writes_only p s t"
    by (rule raw_write_effect[OF access])
  show thesis by (rule that[OF w(1) _ w(3)])
    (simp add: observes_def read_place_def bind_v_def w(2) ok pure_v_def emit_def)
qed

lemma retire_writes_only:
  "writes_only q s t \<Longrightarrow> writes_only q s (retire_from (length (stack_slots s)) t)"
  unfolding writes_only_def by (auto simp: retire_observation strong_count_def retire_shape)

lemma frame_disjoint_write:
  "writes_only p s t \<Longrightarrow> separated {p} F \<Longrightarrow> wf_rel R \<Longrightarrow> R s F v a \<Longrightarrow> R t F v a"
proof -
  assume w: "writes_only p s t" and sep: "separated {p} F" and wf: "wf_rel R" and rep: "R s F v a"
  have same: "shared_root t q = shared_root s q" for q
    using w by (cases q; case_tac x1) (simp_all add: writes_only_def)
  show ?thesis by (rule wf_frame[OF wf rep])
    (use w sep wf_valid[OF wf rep] in \<open>auto simp: writes_only_def separated_def agrees_on_def
       valid_footprint_def same\<close>)
qed

end
