theory TV_Callable
  imports TV_Resource_Rules TV_Semantic_Props
begin

section \<open>Function items, specializations and closures\<close>

text \<open>P constrains admissible arguments and E observes each call. The body
  obligation ranges over every receiver placement satisfying the capture
  shape. Consequently a frame change does not require reproving the body.
  The argument and result relations can also represent tuples.\<close>

fun is_function where
  "is_function (VFunction _) = True"
| "is_function (VInstance _ _) = True"
| "is_function (VClosure _ _) = True"
| "is_function _ = False"

abbreviation apply_at where
  "apply_at ge p v w \<equiv> (\<lambda>k. apply_value k (eval_fuel k) ge p v [w])"

definition fn_body ::
  "genv \<Rightarrow> 'a value_rel \<Rightarrow> 'b value_rel \<Rightarrow>
   (memory \<Rightarrow> footprint \<Rightarrow> place \<Rightarrow> footprint \<Rightarrow> rval \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow>
   (memory \<Rightarrow> footprint \<Rightarrow> rval \<Rightarrow> memory \<Rightarrow> footprint \<Rightarrow> rval \<Rightarrow> bool) \<Rightarrow>
   shape \<Rightarrow> footprint \<Rightarrow> rval \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> bool" where
  "fn_body ge R T P E B F v f \<longleftrightarrow>
    (\<forall>s p G w x. B s F v \<longrightarrow> observes s p = ResVal v \<longrightarrow> R s G w x \<longrightarrow> P s F p G w x \<longrightarrow>
      reaches (apply_at ge p v w) s (\<lambda>y t. mem_extends s t \<and> agrees_on (insert p F) s t \<and>
        (\<exists>H. T t H y (f x) \<and> E s G w t H y)))"

definition rel_fn where
  "rel_fn ge R T P E s F v f \<longleftrightarrow> is_function v \<and>
    (\<exists>B. wf B \<and> B s F v \<and> fn_body ge R T P E B F v f)"

lemma wf_rel_fn: "wf_rel (rel_fn ge R T P E)"
  unfolding wf_rel_def rel_fn_def
  by (meson wf_use(1) wf_use(2) wf_use(3) wf_use(4))

lemma apply_fn:
  assumes rep: "rel_fn ge R T P E s F v f" and ptr: "observes s p = ResVal v"
    and arg: "R s G w x" and pre: "P s F p G w x"
  obtains y t H where "runs (apply_at ge p v w) s y t"
    "T t H y (f x)" "E s G w t H y" "mem_extends s t"
    "agrees_on (insert p F) s t" "rel_fn ge R T P E t F v f"
proof -
  obtain B where b: "B s F v" and call: "fn_body ge R T P E B F v f"
    using rep by (auto simp: rel_fn_def)
  obtain y t H where run: "runs (apply_at ge p v w) s y t" and ext: "mem_extends s t"
    and agr: "agrees_on (insert p F) s t" and out: "T t H y (f x)" "E s G w t H y"
    using call b ptr arg pre unfolding fn_body_def reaches_def by blast
  show thesis apply (rule that[OF run out ext agr])
    apply (rule wf_frame[OF wf_rel_fn])
    apply (rule rep)
    using agr ext by auto
qed

definition capture_shape :: "closure_code \<Rightarrow> ast_index list \<Rightarrow> shape list \<Rightarrow> shape" where
  "capture_shape d ns Bs s F v \<longleftrightarrow> distinct ns \<and> (\<exists>fs. v = VClosure d fs \<and>
       map fst fs = ns \<and> fields_of Bs s F (map snd fs))"

lemma wf_captures:
  assumes ok: "list_all (sound_shape intact) Bs"
  shows "wf (capture_shape d ns Bs)"
proof -
  have intact: "intact (VClosure d fs) = list_all intact (map snd fs)" for fs
    by (induction fs) (auto split: prod.splits)
  show ?thesis
    unfolding sound_shape_def[of _ "capture_shape d ns Bs"] capture_shape_def
    by (auto simp only: intact dest: wf_use(1-3)[OF wf_seq[OF ok]])
       (blast intro: wf_use(4)[OF wf_seq[OF ok]])
qed

lemma closure_repI:
  assumes wf: "list_all (sound_shape intact) Bs" and names: "distinct (map fst fs)"
    and env: "fields_of Bs s F (map snd fs)"
    and code: "fn_body ge R T P E (capture_shape d (map fst fs) Bs) F (VClosure d fs) f"
  shows "rel_fn ge R T P E s F (VClosure d fs) f"
  unfolding rel_fn_def
  by (intro conjI, simp, rule exI, rule conjI[OF wf_captures[OF wf]],
      rule conjI[OF _ code]) (simp add: capture_shape_def names env)

lemma function_itemI:
  assumes item: "v = VFunction path \<and> ts = [] \<or> v = VInstance path ts"
    and call: "\<And>s p G w x. observes s p = ResVal v \<Longrightarrow> R s G w x \<Longrightarrow> P s {} p G w x \<Longrightarrow>
      tv_instance_at ge path ts [w] s (\<lambda>y t. mem_extends s t \<and> agrees_on {p} s t \<and>
        (\<exists>H. T t H y (f x) \<and> E s G w t H y))"
  shows "rel_fn ge R T P E s {} v f"
proof -
  let ?B = "\<lambda>s F z. F = {} \<and> z = v"
  have ok: "wf ?B" using item by (auto simp: sound_shape_def)
  have body: "fn_body ge R T P E ?B {} v f"
    unfolding fn_body_def
    apply (intro allI impI)
    subgoal for u p G w x
      using call[of u p G w x] item
      by (auto simp: apply_value_def eval_call_with_types_def)
    done
  show ?thesis unfolding rel_fn_def
    apply (rule conjI)
     using item apply auto[1]
    by (rule exI[of _ ?B], rule conjI[OF ok], rule conjI[OF _ body], simp)
qed

section \<open>A shared callable remains available for the next invocation\<close>

abbreviation through where
  "through ge q w \<equiv> (\<lambda>k. do { pair \<leftarrow> callable_place k q;
      apply_value k (eval_fuel k) ge (fst pair) (snd pair) [w] })"

lemma rc_target:
  assumes ptr: "observes s q = ResVal (VRc h)" and obj: "observes s (heap_root h) = ResVal v"
    and fn: "is_function v"
  shows "runs (\<lambda>k. callable_place k q) s (heap_root h,v) s"
proof -
  have none: "pointer_place v = None" using fn by (cases v) auto
  show ?thesis
    by (rule runs_shift, rule runs_shift)
       (simp add: runs_def bind_v_def pure_v_def emit_def none
         ptr[unfolded observes_read] obj[unfolded observes_read])
qed

lemma rc_functionE:
  assumes r: "rel_rc (rel_fn ge R T P E) s K (VRc h) f"
  obtains F v where "K = insert (heap_root h) F" "shared_root s (heap_root h)"
    "observes s (heap_root h) = ResVal v" "rel_fn ge R T P E s F v f"
  using r unfolding rel_pointer_def rel_at_def by auto

lemma call_shared_fn:
  assumes r: "rel_rc (rel_fn ge R T P E) s K (VRc h) f"
    and ptr: "observes s q = ResVal (VRc h)" and arg: "R s G w x"
    and pre: "\<And>F. K = insert (heap_root h) F \<Longrightarrow> P s F (heap_root h) G w x"
  obtains y t H where "runs (through ge q w) s y t"
    "T t H y (f x)" "E s G w t H y" "mem_extends s t"
    "agrees_on K s t" "rel_rc (rel_fn ge R T P E) t K (VRc h) f"
proof -
  obtain F v where k: "K = insert (heap_root h) F" and obj: "observes s (heap_root h) = ResVal v"
    and fn: "rel_fn ge R T P E s F v f" by (rule rc_functionE[OF r]) assumption+
  have get: "runs (\<lambda>k. callable_place k q) s (heap_root h,v) s"
    by (rule rc_target[OF ptr obj]) (use fn in \<open>simp add: rel_fn_def\<close>)
  obtain y t H where run: "runs (apply_at ge (heap_root h) v w) s y t"
    and out: "T t H y (f x)" "E s G w t H y" and ext: "mem_extends s t"
    and agr: "agrees_on K s t" unfolding k by (rule apply_fn[OF fn obj arg pre[OF k]]) assumption+
  show thesis
    apply (rule that[OF _ out ext agr])
     apply (rule runs_bind[OF get], simp only: fst_conv snd_conv run)
    apply (rule wf_frame[OF wf_rel_pointer[OF wf_rel_fn]])
      apply (rule r)
     apply (rule agr)
    by (rule ext)
qed

end
