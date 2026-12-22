theory TV_Transfer
  imports TV_Resource_Rules
begin

section \<open>Reading, copying and moving a value\<close>

lemma write_agrees:
  assumes w: "writes_only p s t" and sep: "separated {p} F" and ok: "valid_footprint s F"
  shows "agrees_on F s t"
proof -
  have same: "shared_root t q = shared_root s q" for q
    using w by (cases q; case_tac x1) (simp_all add: writes_only_def)
  show ?thesis using w sep ok by (auto simp: writes_only_def separated_def agrees_on_def
    valid_footprint_def same)
qed

lemma represented_write_frame:
  "wf_rel R \<Longrightarrow> stable_resources A \<Longrightarrow> represented R A s W v x \<Longrightarrow>
   writes_only p s t \<Longrightarrow> separated {p} (dependencies W) \<Longrightarrow> represented R A t W v x"
  by (rule represented_frame[where s=s])
     (auto intro: write_agrees simp: represented_def resource_ok_def dest: writes_only_def[THEN iffD1])

lemma copy_located:
  assumes r: "located R A s p W v x" and cp: "copy_ty ge ty" and share: "exclusive W = {}"
  shows "execute (read_or_move ge ty p) s = (ResVal v,s) \<and> located R A s p W v x \<and>
         represented R A s W v x \<and> compatible W (rooted p W)"
  using located_read[OF r] r cp share
  by (auto simp: read_or_move_def compatible_def rooted_def join_resources_def
       exclusive_def located_def separated_def)

lemma writable_observed:
  "observes s p = ResVal v \<Longrightarrow> \<not> shared_root s p \<Longrightarrow> writable s p"
  by (cases p; case_tac x1) (auto simp: observed_value option_success simp del: root_value.simps)

lemma require_success:
  "execute (require_v a) s = (ResVal v,s) \<longleftrightarrow> a = Some v"
  by (cases a) (auto simp: emit_def pure_v_def)

lemma move_located:
  assumes wf: "wf_rel R" "stable_resources A"
    and r: "located R A s p W v x" and mode: "\<not> shared_root s p"
  obtains t where "execute (move_place p) s = (ResVal v,t)"
    "\<not> readable t p" "writable t p" "writes_only p s t" "represented R A t W v x"
proof -
  have obs: "observes s p = ResVal v" and sep: "separated {p} (dependencies W)"
    and rep: "represented R A s W v x" using r by (auto simp: located_def)
  obtain t where w: "execute (write_place p VHole) s = (ResVal (),t)"
    "execute (peek_place p) t = (ResVal VHole,t)" "writes_only p s t"
    by (rule raw_write_effect[OF writable_observed[OF obs mode]])
  have rd: "execute (read_place p) s = (ResVal v,s)" using obs by (simp add: observes_read)
  have mv: "execute (move_place p) s = (ResVal v,t)"
    by (simp add: move_place_def bind_v_def rd w(1) pure_v_def emit_def)
  have no: "\<not> readable t p" by (simp add: readable_iff read_place_def bind_v_def w(2) emit_def)
  have wr: "writable t p" using w(2,3) mode
    by (cases p; case_tac x1)
       (auto simp: writes_only_def require_success option_success simp del: root_value.simps)
  show thesis by (rule that[OF mv no wr w(3) represented_write_frame[OF wf rep w(3) sep]])
qed

lemma install_value:
  assumes wf: "wf_rel R" "stable_resources A"
    and a: "represented R A s W v x" and wr: "writable s p"
    and sep: "separated {p} (dependencies W)"
  obtains t where "execute (write_place p v) s = (ResVal (),t)"
    "located R A t p W v x" "writes_only p s t"
proof -
  have ok: "intact v" using a by (auto simp: represented_def intro: wf_intact[OF wf(1)])
  obtain t where w: "execute (write_place p v) s = (ResVal (),t)"
    "observes t p = ResVal v" "writes_only p s t" by (rule write_effect[OF wr ok])
  show thesis by (rule that[OF w(1) _ w(3)])
    (simp add: located_def w(2) represented_write_frame[OF wf a w(3) sep] sep)
qed

lemma move_to_slot:
  assumes wf: "wf_rel R" "stable_resources A"
    and r: "located R A s p W v x" and mode: "\<not> shared_root s p"
  obtains t q where
    "execute (do { y \<leftarrow> move_place p; alloc_slot (StackValue y) }) s = (ResVal q,t)"
    "\<not> readable t p" "located R A t q W v x" "\<not> overlaps p q"
proof -
  obtain u where mv: "execute (move_place p) s = (ResVal v,u)" and no: "\<not> readable u p"
    and wr: "writable u p" and rep: "represented R A u W v x" by (rule move_located[OF wf r mode])
  let ?q = "Place (StackSlot (length (stack_slots u))) []"
  let ?t = "u\<lparr>stack_slots := stack_slots u @ [StackValue v]\<rparr>"
  have eq: "root_value ?t a = root_value u a" if "root_value u a \<noteq> None" for a
    using that by (cases a) (auto simp: nth_append split: if_splits)
  have disj: "\<not> overlaps p ?q" and unread: "\<not> readable ?t p"
    using wr no by (cases p; case_tac x1; auto simp: nth_append split: if_splits option.splits)+
  have old: "observes ?t p' = observes u p' \<and> shared_root ?t p' = shared_root u p' \<and>
      \<not> overlaps ?q p'" if dep: "p' \<in> dependencies W" for p'
  proof -
    obtain y where "observes u p' = ResVal y" using rep dep
      by (auto simp: represented_def resource_ok_def valid_footprint_def)
    then have live: "\<And>a ps. p' = Place a ps \<Longrightarrow> root_value u a \<noteq> None"
      by (auto dest: observes_has_root)
    obtain a ps where e: "p' = Place a ps" by (cases p') auto
    have same: "observes ?t p' = observes u p'"
      unfolding e by (rule observes_root_cong[OF eq[OF live[OF e]]])
    show ?thesis using live[OF e] same by (cases a) (auto simp: e strong_count_def split: if_splits)
  qed
  have payload: "represented R A ?t W v x"
    by (rule represented_frame[OF wf rep]) (auto simp: agrees_on_def mem_extends_def dest: old)
  have ok: "intact v" using rep by (auto simp: represented_def intro: wf_intact[OF wf(1)])
  show thesis
    apply (rule that[OF _ unread _ disj])
     apply (simp add: bind_v_def mv alloc_slot_def)
    using old by (auto simp: located_def observed_value ok payload separated_def)
qed

section \<open>Discard the previous contents before assigning through a loan\<close>

lemma drop_agrees:
  assumes own: "owns_within U v" "ownership_closed U s"
    and sep: "\<And>h fs. Place (HeapCell h) fs \<in> F \<Longrightarrow> h \<notin> U"
  shows "agrees_on F s (drop_value v s)"
proof (unfold agrees_on_def, intro ballI)
  fix p assume "p \<in> F"
  then show "observes (drop_value v s) p = observes s p \<and>
     shared_root (drop_value v s) p = shared_root s p"
    by (cases p; case_tac x1)
      (auto simp: strong_count_def drop_frame[OF own, THEN conjunct2] sep
        simp del: at_nat.simps intro!: observes_root_cong)
qed

lemma assign_located:
  assumes wf: "wf_rel R" "stable_resources A" and old: "observes s p = ResVal z"
    and mode: "\<not> shared_root s p" and rhs: "represented R A s W v x"
    and sep: "separated {p} (dependencies W)"
    and keep: "agrees_on (insert p (dependencies W)) s (drop_value z s)"
  obtains t where "execute (assign_place p v) s = (ResVal (),t)"
    "located R A t p W v x" "writes_only p (drop_value z s) t"
    "represented (rel_mut_ref R) (ref_access Mut R A) t (loan Mut p W) (VRef Mut p) x"
proof -
  let ?u = "drop_value z s"
  have peek: "execute (peek_place p) s = (ResVal z,s)"
    using old by (cases p) (auto simp: observed_value pure_v_def emit_def)
  have access: "writable s p" by (rule writable_observed[OF old mode])
  have before: "writable ?u p" using keep old mode by (auto intro: writable_observed)
  have rep: "represented R A ?u W v x"
    by (rule represented_frame[OF wf rhs]) (use keep in \<open>auto simp: mem_extends_def\<close>)
  obtain t where w: "execute (write_place p v) ?u = (ResVal (),t)"
    "located R A t p W v x" "writes_only p ?u t" by (rule install_value[OF wf rep before sep])
  have result: "execute (assign_place p v) s = (ResVal (),t)"
    by (simp add: assign_place_def access bind_v_def peek discard_def w)
  have eq: "shared_root t p = shared_root ?u p" using w(3)
    by (cases p; case_tac x1) (auto simp: writes_only_def)
  show thesis by (rule that[OF result w(2,3)], rule borrow[OF w(2)])
    (use eq mode keep in auto)
qed


section \<open>New and cloned owners\<close>

lemma allocate_box:
  assumes wf: "wf_rel R" "stable_resources A" and r: "represented R A s W v x"
  defines "h \<equiv> length (heap_cells s)" and "t \<equiv> s\<lparr>heap_cells := heap_cells s @ [BoxValue v]\<rparr>"
  shows "execute (alloc_heap (BoxValue v)) s = (ResVal h,t)"
    "represented (rel_box R) (box_access R A) t (rooted (heap_root h) W) (VBox h) x"
    "separated {heap_root h} (dependencies W)" "clone_frame s t"
proof -
  show "execute (alloc_heap (BoxValue v)) s = (ResVal h,t)" by (simp add: h_def t_def alloc_heap_def)
  show cf: "clone_frame s t" by (auto simp: clone_frame_def t_def nth_append)
  have a: "R s (dependencies W) v x" using r by (simp add: represented_def)
  show sep: "separated {heap_root h} (dependencies W)"
    unfolding h_def by (rule box_new_footprint(2)[OF wf(1) a])
  show "represented (rel_box R) (box_access R A) t (rooted (heap_root h) W) (VBox h) x"
    apply (rule box_accessI)
     using represented_clone_frame[OF wf r cf] wf_intact[OF wf(1) a] sep
    by (simp_all add: located_def observes_heap_root t_def h_def strong_count_def)
qed

lemma allocate_rc:
  assumes wf: "wf_rel R" and r: "R s F v x"
  defines "h \<equiv> length (heap_cells s)" and "t \<equiv> s\<lparr>heap_cells := heap_cells s @ [RcValue 1 v]\<rparr>"
  shows "execute (alloc_heap (RcValue 1 v)) s = (ResVal h,t)"
    "represented (rel_rc R) (shared_value (rel_rc R)) t
       (shared_places (insert (heap_root h) F)) (VRc h) x"
    "separated {heap_root h} F" "strong_count t h = 1" "clone_frame s t"
proof -
  show "execute (alloc_heap (RcValue 1 v)) s = (ResVal h,t)" "strong_count t h = 1"
    by (simp_all add: h_def t_def alloc_heap_def strong_count_def)
  show cf: "clone_frame s t" by (auto simp: clone_frame_def t_def nth_append)
  have "rel_rc R t (insert (heap_root h) F) (VRc h) x"
    using clone_transport[OF wf r cf] wf_intact[OF wf r]
    by (auto simp: rc_iff t_def h_def)
  then show "represented (rel_rc R) (shared_value (rel_rc R)) t
       (shared_places (insert (heap_root h) F)) (VRc h) x"
    by (rule fixed_accessI(2)[OF wf_rel_pointer[OF wf]])
  show "separated {heap_root h} F" by (rule fresh_separated[OF _ wf_valid[OF wf r]])
    (auto simp: h_def fresh_heap_def)
qed

lemma clone_rc_owner:
  assumes wf: "wf_rel R" and rep: "rel_rc R s F (VRc h) x"
  obtains t where "runs (\<lambda>k. clone_val k (VRc h)) s (VRc h) t"
    "strong_count t h = Suc (strong_count s h)" "drop_value (VRc h) t = s"
    "represented (rel_rc R) (shared_value (rel_rc R)) t (shared_places F) (VRc h) x"
    "compatible (shared_places F) (shared_places F)" "clone_frame s t"
    "length (heap_cells t) = length (heap_cells s)"
proof -
  obtain n v where cell: "at_nat (heap_cells s) h = Some (RcValue (Suc n) v)"
    using rep by (auto simp: rc_iff simp del: at_nat.simps)
  have lt: "h < length (heap_cells s)" and nth: "heap_cells s ! h = RcValue (Suc n) v"
    using cell by (auto split: if_splits)
  let ?t = "s\<lparr>heap_cells := (heap_cells s)[h := RcValue (Suc (Suc n)) v]\<rparr>"
  have run: "runs (\<lambda>k. clone_val k (VRc h)) s (VRc h) ?t"
    by (rule runs_shift) (simp add: retain_rc_def cell del: at_nat.simps)
  have new: "at_nat (heap_cells ?t) h = Some (RcValue (Suc (Suc n)) v)" by (simp add: lt)
  have drop: "drop_value (VRc h) ?t = s" by (simp add: drop_rc_shared[OF new] nth[symmetric])
  have cf: "clone_frame s ?t" by (rule runs_clone_frame[OF run])
  have r: "rel_rc R ?t F (VRc h) x" by (rule clone_transport[OF wf_rel_pointer[OF wf] rep cf])
  show thesis by (rule that[OF run _ drop fixed_accessI(2)[OF wf_rel_pointer[OF wf] r]
      sharing_is_allowed cf]) (simp_all add: strong_count_def lt nth)
qed

theorem clone_owned:
  assumes wf: "wf_rel R" and cl: "clone_rel R fresh_clone" and r: "R s F v x"
  obtains w t G where "runs (\<lambda>k. clone_val k v) s w t"
    "represented R (owned_value R) t (own_places F) v x"
    "represented R (owned_value R) t (own_places G) w x"
    "compatible (own_places F) (own_places G)" "G \<subseteq> fresh_heap s" "clone_frame s t"
proof -
  obtain w t G where run: "runs (\<lambda>k. clone_val k v) s w t" and out: "R t G w x"
    and fresh: "G \<subseteq> fresh_heap s" by (rule clone_relD[OF cl r]) (simp add: fresh_clone_def)
  have cf: "clone_frame s t" by (rule runs_clone_frame[OF run])
  have sep: "separated G F" by (rule fresh_separated[OF fresh wf_valid[OF wf r]])
  show thesis by (rule that[OF run fixed_accessI(1)[OF wf clone_transport[OF wf r cf]]
        fixed_accessI(1)[OF wf out] _ fresh cf])
    (simp add: compatible_def exclusive_def sep separated_sym[OF sep])
qed

theorem clone_nested_rc:
  assumes wf: "wf_rel R" and r: "rel_rc R s F (VRc h) x"
    and cell: "at_nat (heap_cells s) b = Some (BoxValue (VRc h))"
    and sep: "separated {heap_root b} F"
  defines "j \<equiv> length (heap_cells s)"
  obtains u where "runs (\<lambda>k. clone_val k (VBox b)) s (VBox j) u"
    "represented (rel_box (rel_rc R)) (box_access (rel_rc R) (shared_value (rel_rc R)))
        u (rooted (heap_root b) (shared_places F)) (VBox b) x"
    "represented (rel_box (rel_rc R)) (box_access (rel_rc R) (shared_value (rel_rc R)))
        u (rooted (heap_root j) (shared_places F)) (VBox j) x"
    "compatible (rooted (heap_root b) (shared_places F)) (rooted (heap_root j) (shared_places F))"
    "b \<noteq> j" "strong_count u h = Suc (strong_count s h)"
proof -
  have wf': "wf_rel (rel_rc R)" by (rule wf_rel_pointer[OF wf])
  obtain t where run: "runs (\<lambda>k. clone_val k (VRc h)) s (VRc h) t"
    and count: "strong_count t h = Suc (strong_count s h)"
    and inner: "represented (rel_rc R) (shared_value (rel_rc R)) t (shared_places F) (VRc h) x"
    and len: "length (heap_cells t) = length (heap_cells s)"
    by (rule clone_rc_owner[OF wf r]) assumption+
  let ?u = "t\<lparr>heap_cells := heap_cells t @ [BoxValue (VRc h)]\<rparr>"
  have read: "runs (\<lambda>_. read_place (heap_root b)) s (VRc h) s"
    by (simp only: runs_const, rule read_heap_root[OF cell], simp)
  have alloc: "runs (\<lambda>_. alloc_heap (BoxValue (VRc h))) t j ?u" by (simp add: alloc_heap_def len j_def)
  have cloned: "runs (\<lambda>k. clone_val k (VBox b)) s (VBox j) ?u"
    apply (rule runs_shift) unfolding clone_val.simps rval.case
    by (rule runs_bind[OF read], rule runs_bind[OF run], rule runs_bind[OF alloc], rule runs_pure)
  have before: "located (rel_rc R) (shared_value (rel_rc R)) s (heap_root b) (shared_places F) (VRc h) x"
    by (simp add: located_def sep fixed_accessI(2)[OF wf' r] observes_heap_root cell del: at_nat.simps)
  have mode: "strong_count s b = 0" by (simp add: strong_count_def cell del: at_nat.simps)
  note orig = represented_clone_frame[OF wf_rel_pointer[OF wf'] stable_box[OF wf' stable_fixed[OF wf']]
     box_accessI[OF before mode] runs_clone_frame[OF cloned]]
  note fresh = allocate_box[OF wf' stable_fixed[OF wf'] inner, unfolded len j_def[symmetric]]
  have bh: "b \<noteq> j" using cell by (auto simp: j_def split: if_splits)
  have hh: "h < length (heap_cells t)" using r by (auto simp: rc_iff len split: if_splits)
  show thesis
    apply (rule that[OF cloned orig fresh(2) _ bh])
     using fresh(3) sep bh apply (auto simp: compatible_def rooted_def join_resources_def
       exclusive_def dependencies_def separated_def)[1]
    using count hh by (simp add: strong_count_def nth_append)
qed

end
