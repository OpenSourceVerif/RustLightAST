theory TV_Place_Rel
  imports TV_Mem_Props
begin

section \<open>Dependence on places\<close>

text \<open>Footprints describe the places read by a representation. They are
  independent of exclusive ownership. The same relation is used by
  value constructors, primitive operations and call specifications.\<close>

type_synonym footprint = "place set"
type_synonym 'a value_rel = "memory \<Rightarrow> footprint \<Rightarrow> rval \<Rightarrow> 'a \<Rightarrow> bool"
type_synonym 'a place_rel = "memory \<Rightarrow> footprint \<Rightarrow> place \<Rightarrow> 'a \<Rightarrow> bool"

fun overlaps :: "place \<Rightarrow> place \<Rightarrow> bool" where
  "overlaps (Place a ps) (Place b qs) =
    (a = b \<and> ((\<exists>zs. ps @ zs = qs) \<or> (\<exists>zs. qs @ zs = ps)))"

definition separated :: "footprint \<Rightarrow> footprint \<Rightarrow> bool" where
  "separated F G \<longleftrightarrow> (\<forall>p\<in>F. \<forall>q\<in>G. \<not> overlaps p q)"

lemma overlaps_refl[simp]: "overlaps p p"
  by (cases p) auto

lemma overlaps_child[simp]: "overlaps p (subplace p i)"
  by (cases p) auto

lemma separated_disjoint: "separated F G \<Longrightarrow> F \<inter> G = {}"
  unfolding separated_def by (blast intro: overlaps_refl)

definition observes where
  "observes s p = fst (execute (read_place p) s)"

definition valid_footprint where
  "valid_footprint s F \<longleftrightarrow> (\<forall>p\<in>F. \<exists>v. observes s p = ResVal v)"

text \<open>A representation may depend on the storage kind. A clone can change
  the number of owners without changing the represented value.\<close>
fun shared_root :: "memory \<Rightarrow> place \<Rightarrow> bool" where
  "shared_root s (Place (HeapCell h) _) = (strong_count s h \<noteq> 0)"
| "shared_root s (Place (StackSlot _) _) = False"

definition agrees_on where
  "agrees_on F s t \<longleftrightarrow> (\<forall>p\<in>F. observes t p = observes s p \<and>
    shared_root t p = shared_root s p)"

lemma agrees_on_subset:
  "agrees_on F s t \<Longrightarrow> G \<subseteq> F \<Longrightarrow> agrees_on G s t"
  unfolding agrees_on_def by blast

lemma valid_footprint_union[simp]:
  "valid_footprint s (F \<union> G) \<longleftrightarrow> valid_footprint s F \<and> valid_footprint s G"
  unfolding valid_footprint_def by blast

definition wf_rel :: "'a value_rel \<Rightarrow> bool" where
  "wf_rel R \<longleftrightarrow> (\<forall>s F v x. R s F v x \<longrightarrow>
    intact v \<and> finite F \<and> valid_footprint s F \<and>
    (\<forall>t. agrees_on F s t \<longrightarrow> mem_extends s t \<longrightarrow> R t F v x))"

definition unique_rel :: "'a value_rel \<Rightarrow> bool" where
  "unique_rel R \<longleftrightarrow> (\<forall>s F G v x y. R s F v x \<longrightarrow> R s G v y \<longrightarrow> x = y)"

lemma wf_frame:
  "wf_rel R \<Longrightarrow> R s F v x \<Longrightarrow> agrees_on F s t \<Longrightarrow> mem_extends s t \<Longrightarrow> R t F v x"
  unfolding wf_rel_def by blast

lemma wf_rel_facts:
  "wf_rel R \<Longrightarrow> R s F v x \<Longrightarrow> intact v \<and> finite F \<and> valid_footprint s F"
  unfolding wf_rel_def by blast

section \<open>Value and place constructors\<close>

definition rel_scalar :: "('a \<Rightarrow> rval) \<Rightarrow> 'a value_rel" where
  "rel_scalar encode s F v x \<longleftrightarrow> F = {} \<and> v = encode x"

lemma wf_rel_scalar:
  "(\<And>x. intact (encode x)) \<Longrightarrow> wf_rel (rel_scalar encode)"
  unfolding wf_rel_def rel_scalar_def valid_footprint_def by simp

lemma unique_rel_scalar: "inj encode \<Longrightarrow> unique_rel (rel_scalar encode)"
  unfolding unique_rel_def rel_scalar_def inj_def by blast

definition rel_at :: "'a value_rel \<Rightarrow> 'a place_rel" where
  "rel_at R s F p x \<longleftrightarrow>
    (\<exists>v G. observes s p = ResVal v \<and> R s G v x \<and> F = insert p G)"

lemma rel_at_scalar[simp]:
  "rel_at (rel_scalar encode) s F p x \<longleftrightarrow> F = {p} \<and> observes s p = ResVal (encode x)"
  unfolding rel_at_def rel_scalar_def by auto

lemma rel_at_frame:
  assumes "wf_rel R" "rel_at R s F p x" "agrees_on F s t" "mem_extends s t"
  shows "rel_at R t F p x"
proof -
  obtain v G where r: "observes s p = ResVal v" "R s G v x" "F = insert p G"
    using assms(2) unfolding rel_at_def by blast
  have same: "observes t p = ResVal v" using assms(3) r unfolding agrees_on_def by auto
  have "R t G v x" using wf_frame[OF assms(1) r(2) _ assms(4)] assms(3) r(3)
    by (blast intro: agrees_on_subset)
  with r(3) same show ?thesis unfolding rel_at_def by blast
qed

fun pointer_fits :: "rval \<Rightarrow> bool \<Rightarrow> bool" where
  "pointer_fits (VBox _) shared = (\<not> shared)"
| "pointer_fits (VRc _) shared = shared"
| "pointer_fits (VRef _ _) _ = True"
| "pointer_fits _ _ = False"

definition rel_pointer :: "(rval \<Rightarrow> bool) \<Rightarrow> 'a value_rel \<Rightarrow> 'a value_rel" where
  "rel_pointer tag R s F v x \<longleftrightarrow>
    tag v \<and> (\<exists>p. pointer_place v = Some p \<and> pointer_fits v (shared_root s p) \<and> rel_at R s F p x)"

abbreviation rel_box where "rel_box \<equiv> rel_pointer (\<lambda>v. \<exists>h. v = VBox h)"
abbreviation rel_rc where "rel_rc \<equiv> rel_pointer (\<lambda>v. \<exists>h. v = VRc h)"
abbreviation rel_ref where "rel_ref mode \<equiv> rel_pointer (\<lambda>v. \<exists>p. v = VRef mode p)"

lemma wf_rel_pointer:
  assumes wf: "wf_rel R"
  shows "wf_rel (rel_pointer tag R)"
proof (unfold wf_rel_def, intro allI impI)
  fix s F v x assume "rel_pointer tag R s F v x"
  then obtain p where facts: "tag v" "pointer_place v = Some p" "rel_at R s F p x" "pointer_fits v (shared_root s p)"
    unfolding rel_pointer_def by blast
  obtain w G where g: "observes s p = ResVal w" "R s G w x" "F = insert p G"
    using facts(3) unfolding rel_at_def by blast
  have "intact v" using facts(2) by (cases v) auto
  moreover have "finite F \<and> valid_footprint s F"
    using wf_rel_facts[OF wf g(2)] g unfolding valid_footprint_def by auto
  moreover have "\<forall>t. agrees_on F s t \<longrightarrow> mem_extends s t \<longrightarrow> rel_pointer tag R t F v x"
  proof (intro allI impI)
    fix t assume a: "agrees_on F s t" and m: "mem_extends s t"
    have "shared_root t p = shared_root s p" using a g(3) unfolding agrees_on_def by auto
    with facts rel_at_frame[OF wf facts(3) a m] show "rel_pointer tag R t F v x"
      unfolding rel_pointer_def by (intro conjI exI[of _ p]) auto
  qed
  ultimately show "intact v \<and> finite F \<and> valid_footprint s F \<and>
    (\<forall>t. agrees_on F s t \<longrightarrow> mem_extends s t \<longrightarrow> rel_pointer tag R t F v x)" by blast
qed

lemma unique_rel_pointer:
  "unique_rel R \<Longrightarrow> unique_rel (rel_pointer tag R)"
  unfolding unique_rel_def rel_pointer_def rel_at_def by auto

text \<open>Shared fields can depend on the same place. The separate predicate
  separated is imposed only on resources required to be exclusive.\<close>

definition rel_pair :: "'a value_rel \<Rightarrow> 'b value_rel \<Rightarrow> ('a \<times> 'b) value_rel" where
  "rel_pair R T s F v z \<longleftrightarrow> (\<exists>I J a b. v = VTuple [a,b] \<and> F = I \<union> J \<and>
     R s I a (fst z) \<and> T s J b (snd z))"

lemma wf_rel_pair:
  assumes r: "wf_rel R" and u: "wf_rel T"
  shows "wf_rel (rel_pair R T)"
proof (unfold wf_rel_def, intro allI impI)
  fix s F v z assume "rel_pair R T s F v z"
  then obtain I J a b where e: "v = VTuple [a,b]" "F = I \<union> J"
    and l: "R s I a (fst z)" and h: "T s J b (snd z)"
    unfolding rel_pair_def by blast
  have tr: "rel_pair R T t F v z" if a: "agrees_on F s t" and m: "mem_extends s t" for t
  proof -
    have "R t I a (fst z)" using wf_frame[OF r l _ m] e(2) a by (blast intro: agrees_on_subset)
    moreover have "T t J b (snd z)" using wf_frame[OF u h _ m] e(2) a by (blast intro: agrees_on_subset)
    ultimately show ?thesis using e unfolding rel_pair_def by blast
  qed
  show "intact v \<and> finite F \<and> valid_footprint s F \<and>
    (\<forall>t. agrees_on F s t \<longrightarrow> mem_extends s t \<longrightarrow> rel_pair R T t F v z)"
    using wf_rel_facts[OF r l] wf_rel_facts[OF u h] tr by (simp add: e)
qed

lemma unique_rel_pair:
  "unique_rel R \<Longrightarrow> unique_rel T \<Longrightarrow> unique_rel (rel_pair R T)"
  unfolding unique_rel_def rel_pair_def by (fastforce intro: prod_eqI)

abbreviation rel_unit where "rel_unit \<equiv> rel_scalar (\<lambda>_::unit. VUnit)"
abbreviation rel_bool where "rel_bool \<equiv> rel_scalar VBool"
abbreviation rel_int where "rel_int tag \<equiv> rel_scalar (VInt tag)"
abbreviation rel_shared_ref where "rel_shared_ref \<equiv> rel_ref Shared"
abbreviation rel_mut_ref where "rel_mut_ref \<equiv> rel_ref Mut"
abbreviation heap_root where "heap_root h \<equiv> Place (HeapCell h) []"

lemma wf_scalars: "wf_rel rel_unit" "wf_rel rel_bool" "wf_rel (rel_int tag)"
  by (rule wf_rel_scalar, simp)+

lemma wf_intact: "wf_rel R \<Longrightarrow> R s F v a \<Longrightarrow> intact v"
  by (blast dest: wf_rel_facts)
lemma wf_valid: "wf_rel R \<Longrightarrow> R s F v a \<Longrightarrow> valid_footprint s F"
  by (blast dest: wf_rel_facts)

lemma observes_read:
  "observes s p = ResVal v \<longleftrightarrow> execute (read_place p) s = (ResVal v,s)"
  unfolding observes_def by (metis fst_conv prod.collapse read_place_state)

lemma observes_heap_root:
  "observes s (heap_root h) = ResVal v \<longleftrightarrow>
    (at_nat (heap_cells s) h = Some (BoxValue v) \<or>
     (\<exists>n. at_nat (heap_cells s) h = Some (RcValue (Suc n) v))) \<and> intact v"
  apply (cases "at_nat (heap_cells s) h")
   apply (simp add: observes_def read_place_def bind_v_def emit_def del: at_nat.simps)
  subgoal for c
    apply (cases c)
       apply (auto simp: observes_def read_place_def bind_v_def emit_def pure_v_def
         simp del: at_nat.simps split: if_splits)
    subgoal for n by (cases n) auto
    done
  done

lemma box_iff:
  "rel_box R s F v a \<longleftrightarrow> (\<exists>h x G. v = VBox h \<and> F = insert (heap_root h) G \<and>
    strong_count s h = 0 \<and> observes s (heap_root h) = ResVal x \<and> R s G x a)"
  unfolding rel_pointer_def rel_at_def by auto blast

lemma rc_iff:
  "rel_rc R s F v a \<longleftrightarrow> (\<exists>h n x G. v = VRc h \<and> F = insert (heap_root h) G \<and>
    at_nat (heap_cells s) h = Some (RcValue (Suc n) x) \<and> intact x \<and> R s G x a)"
  unfolding rel_pointer_def rel_at_def
  by (auto simp: observes_heap_root strong_count_def simp del: at_nat.simps) blast

lemma shared_ref_frame:
  "wf_rel R \<Longrightarrow> rel_shared_ref R s F v a \<Longrightarrow> agrees_on F s t \<Longrightarrow> mem_extends s t \<Longrightarrow>
    rel_shared_ref R t F v a"
  by (meson wf_frame wf_rel_pointer)

lemma ref_iff:
  "rel_ref m R s F (VRef m p) x \<longleftrightarrow> rel_at R s F p x"
  by (simp add: rel_pointer_def)

lemma observes_root_cong:
  "root_value t a = root_value s a \<Longrightarrow> observes t (Place a ps) = observes s (Place a ps)"
  unfolding observes_def read_place_def bind_v_def
  by (cases "Option.bind (root_value s a) (project_value ps)") (simp_all add: emit_def pure_v_def split: if_splits)

lemma observes_has_root:
  "observes s (Place a ps) = ResVal x \<Longrightarrow> root_value s a \<noteq> None"
  by (cases "root_value s a") (auto simp: observes_def read_place_def bind_v_def emit_def)

lemma valid_heap_place:
  "observes s (Place (HeapCell h) ps) = ResVal x \<Longrightarrow> h < length (heap_cells s)"
  by (drule observes_has_root) (auto split: if_splits)

lemma clone_agrees_places:
  assumes frame: "clone_frame s t" and valid: "valid_footprint s F"
  shows "agrees_on F s t"
proof (unfold agrees_on_def, intro ballI)
  fix p assume "p \<in> F"
  then obtain x where obs: "observes s p = ResVal x" using valid unfolding valid_footprint_def by blast
  obtain a ps where p: "p = Place a ps" by (cases p) simp
  show "observes t p = observes s p \<and> shared_root t p = shared_root s p"
  proof (cases a)
    case (StackSlot i)
    then show ?thesis using frame by (auto simp: p clone_frame_def intro!: observes_root_cong)
  next
    case (HeapCell h)
    have valid: "valid_heap s {h}" using valid_heap_place[OF obs[unfolded p HeapCell]]
      by (simp add: valid_heap_def)
    have eq: "root_value t (HeapCell h) = root_value s (HeapCell h)"
      "(strong_count t h = 0) = (strong_count s h = 0)"
      using clone_frame_agrees[OF frame valid] by blast+
    show ?thesis by (simp add: p HeapCell eq(2) observes_root_cong[OF eq(1)])
  qed
qed

definition fresh_heap :: "memory \<Rightarrow> footprint" where
  "fresh_heap s = {p. \<exists>h. p = heap_root h \<and> length (heap_cells s) \<le> h}"

lemma fresh_separated:
  assumes fresh: "J \<subseteq> fresh_heap s" and valid: "valid_footprint s F"
  shows "separated J F"
proof (unfold separated_def, intro ballI)
  fix p q assume p: "p \<in> J" and q: "q \<in> F"
  obtain h where h: "p = heap_root h" "length (heap_cells s) \<le> h"
    using p fresh unfolding fresh_heap_def by blast
  obtain x where read: "observes s q = ResVal x" using valid q unfolding valid_footprint_def by blast
  show "\<not> overlaps p q" using h read by (cases q) (auto dest: valid_heap_place)
qed

section \<open>Stack dependencies across a successful call\<close>

definition no_new_stack_dependency where
  "no_new_stack_dependency s F \<longleftrightarrow>
     (\<forall>i fs. Place (StackSlot i) fs \<in> F \<longrightarrow> i < length (stack_slots s))"

lemma retired_unreadable:
  "n \<le> i \<Longrightarrow> observes (retire_from n t) (Place (StackSlot i) fs) = ResStuck"
  by (simp add: observes_def read_place_def bind_v_def retired_root emit_def del: root_value.simps)

lemma retire_observation:
  assumes read: "observes s p = ResVal v"
  shows "observes (retire_from (length (stack_slots s)) t) p = observes t p"
proof -
  obtain a fs where p: "p = Place a fs" by (cases p) auto
  have root: "root_value s a \<noteq> None" using read unfolding p by (rule observes_has_root)
  show ?thesis unfolding p
  proof (rule observes_root_cong, cases a)
    case (StackSlot i)
    have "i < length (stack_slots s)" using root by (auto simp: StackSlot split: if_splits)
    then show "root_value (retire_from (length (stack_slots s)) t) a = root_value t a"
      by (simp add: StackSlot retire_before del: at_nat.simps)
  next
    case (HeapCell i)
    then show "root_value (retire_from (length (stack_slots s)) t) a = root_value t a"
      by (simp add: retire_shape)
  qed
qed

lemma call_dependencies:
  assumes c: "execute (eval_call k ge p vs) s = (ResVal v,t)"
      and ok: "valid_footprint t F"
  shows "no_new_stack_dependency s F"
proof (unfold no_new_stack_dependency_def, intro allI impI)
  fix i fs
  assume dep: "Place (StackSlot i) fs \<in> F"
  obtain x where obs: "observes t (Place (StackSlot i) fs) = ResVal x"
    using dep ok unfolding valid_footprint_def by blast
  obtain u where t: "t = retire_from (length (stack_slots s)) u" using successful_call[OF c] by blast
  show "i < length (stack_slots s)"
  proof (rule ccontr)
    assume "\<not> i < length (stack_slots s)"
    then have "length (stack_slots s) \<le> i" by simp
    from retired_unreadable[OF this, of u fs] obs t show False by simp
  qed
qed

theorem represented_after_call:
  assumes c: "execute (eval_call k ge p vs) s = (ResVal v,t)"
      and wf: "wf_rel R" and rep: "R t F w x"
  shows "no_new_stack_dependency s F"
  by (rule call_dependencies[OF c wf_valid[OF wf rep]])

lemma no_local_reference:
  assumes c: "execute (eval_call k ge p vs) s = (ResVal v,t)"
      and n: "length (stack_slots s) \<le> i"
  shows "\<not> rel_ref m R t F (VRef m (Place (StackSlot i) fs)) x"
proof -
  obtain u where t: "t = retire_from (length (stack_slots s)) u" using successful_call[OF c] by blast
  have "observes t (Place (StackSlot i) fs) = ResStuck" by (simp only: t retired_unreadable[OF n])
  then show ?thesis by (simp add: rel_pointer_def rel_at_def)
qed


section \<open>Caller representations across resource cleanup\<close>

text \<open>U overapproximates the heap objects owned by the dying slots.
  A value whose representation avoids both those slots and U keeps its
  mathematical interpretation. The premise is about owned edges only.\<close>

theorem cleanup_preserves_rep:
  assumes wf: "wf_rel R" and rep: "R s F v x"
    and own: "scope_within U ids s" and closed: "ownership_closed U s"
    and stack: "\<And>i fs. Place (StackSlot i) fs \<in> F \<Longrightarrow> i \<notin> set ids"
    and heap: "\<And>h fs. Place (HeapCell h) fs \<in> F \<Longrightarrow> h \<notin> U"
  shows "R (cleanup_scope ids s) F v x"
proof (rule wf_frame[OF wf rep])
  show "agrees_on F s (cleanup_scope ids s)"
  proof (unfold agrees_on_def, intro ballI)
    fix p assume dep: "p \<in> F"
    obtain a fs where p: "p = Place a fs" by (cases p) auto
    show "observes (cleanup_scope ids s) p = observes s p \<and>
      shared_root (cleanup_scope ids s) p = shared_root s p"
    proof (cases a)
      case (StackSlot i)
      have "i \<notin> set ids" using stack dep p StackSlot by blast
      then show ?thesis by (auto simp: p StackSlot scope_at simp del: at_nat.simps intro!: observes_root_cong)
    next
      case (HeapCell h)
      have out: "h \<notin> U" using heap dep p HeapCell by blast
      show ?thesis by (auto simp: p HeapCell strong_count_def cleanup_frame[OF own closed out]
        simp del: at_nat.simps intro!: observes_root_cong)
    qed
  qed
  show "mem_extends s (cleanup_scope ids s)" by (simp add: mem_extends_def)
qed

end
