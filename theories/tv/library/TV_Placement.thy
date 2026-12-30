theory TV_Placement
  imports TV_Arithmetic TV_Storage
begin

section \<open>Constructive source coverage for owned and shared inputs\<close>

definition tv_payload :: "shape \<Rightarrow> shape \<Rightarrow> rval \<Rightarrow> bool" where
  "tv_payload D R v \<longleftrightarrow> intact v \<and> owners v = [] \<and> (\<forall>s. D s {} v \<and> R s {} v)"

lemma tv_payload_bool [tv_coverage_rules]:
  "tv_payload p4_bool (p4_exact (VBool b)) (VBool b)"
  by (simp add: tv_payload_def p4_bool_def p4_exact_def p4_atom_def)

lemma tv_payload_unit [tv_coverage_rules]:
  "tv_payload (p4_exact VUnit) (p4_exact VUnit) VUnit"
  by (simp add: tv_payload_def p4_exact_def p4_atom_def)

lemma tv_payload_machine [tv_coverage_rules]:
  "tv_payload (p4_machine t) (p4_exact (VInt t i)) (VInt t i) \<longleftrightarrow> bounded_int t i"
  by (simp add: tv_payload_def p4_machine_def p4_exact_def p4_atom_def bounded_int_def)

lemma tv_payload_big [tv_coverage_rules]:
  "tv_payload (p4_big pos) (p4_exact (VBigInt i)) (VBigInt i) \<longleftrightarrow> (pos \<longrightarrow> 0 \<le> i)"
  by (simp add: tv_payload_def p4_big_def p4_exact_def p4_atom_def)

lemma tv_payload_wrapper [tv_coverage_rules]:
  "tv_payload D R v \<Longrightarrow>
   tv_payload (p4_ctor ge p c [D]) (p4_ctor ge p c [R]) (VCtor (p4_path ge p) (p4_symbol ge c) [v])"
  by (simp add: tv_payload_def tv_one_field)

lemma tv_payload_pair [tv_coverage_rules]:
  "tv_payload D R v \<Longrightarrow> tv_payload E S w \<Longrightarrow>
   tv_payload (p4_tuple [D,E]) (p4_tuple [R,S]) (VTuple [v,w])"
  by (auto simp: tv_payload_def p4_tuple_def separated_def)

inductive tv_pack :: "p4_args \<Rightarrow> p4_args \<Rightarrow> rval list \<Rightarrow> bool" where
  empty: "tv_pack [] [] []"
| cons: "tv_payload D R v \<Longrightarrow> tv_pack ds rs ws \<Longrightarrow>
     tv_pack ((b,D)#ds) ((b,R)#rs) (v#ws)"

lemma tv_pack_no_owners:
  "tv_pack ds rs ws \<Longrightarrow> list_all (\<lambda>v. owners v = []) ws"
  by (induction rule: tv_pack.induct) (auto simp: tv_payload_def)

lemma tv_pack_places:
  assumes pack: "tv_pack ds rs ws" and slots: "stack_slots s = prefix @ map StackValue ws"
  shows "\<exists>vs W. p4_arguments ds s vs W \<and> p4_arguments rs s vs W \<and>
    resource_ok s W \<and> owned W = {} \<and> borrowed_mut W = {} \<and> list_all (\<lambda>v. owners v = []) vs"
  using pack slots
proof (induction arbitrary: prefix rule: tv_pack.induct)
  case empty
  show ?case by (rule exI[of _ "[]"], rule exI[of _ "own_places {}"])
    (simp add: resource_ok_def dependencies_def exclusive_def valid_footprint_def separated_def)
next
  case (cons D R v ds rs ws b)
  have rest: "stack_slots s = (prefix @ [StackValue v]) @ map StackValue ws"
    using cons.prems by simp
  obtain vs W where tail: "p4_arguments ds s vs W" "p4_arguments rs s vs W" "resource_ok s W"
    "owned W = {}" "borrowed_mut W = {}" "list_all (\<lambda>v. owners v = []) vs"
    using cons.IH[OF rest] by blast
  let ?p = "Place (StackSlot (length prefix)) []"
  let ?x = "if b then VRef Shared ?p else v"
  let ?L = "shared_places (if b then {?p} else {})"
  have reads: "observes s ?p = ResVal v" using cons.hyps(1) cons.prems
    by (simp add: tv_payload_def observes_def read_place_def bind_v_def nth_append pure_v_def emit_def)
  have args: "p4_arg b D s ?x ?L" "p4_arg b R s ?x ?L"
    using cons.hyps(1) reads by (cases b; auto simp: tv_payload_def p4_arg_def separated_def)+
  have ok: "resource_ok s ?L" using reads
    by (cases b; auto simp: resource_ok_def dependencies_def exclusive_def valid_footprint_def separated_def)
  have sep: "compatible ?L W" using tail(4,5)
    by (simp add: compatible_def exclusive_def separated_def)
  have pair: "resource_ok s (join_resources ?L W)" by (rule resource_join[OF ok tail(3) sep])
  have a: "p4_arguments ((b,D)#ds) s (?x#vs) (join_resources ?L W)"
    and r: "p4_arguments ((b,R)#rs) s (?x#vs) (join_resources ?L W)"
    using tail(1,2) args sep by (simp only: p4_arguments.simps; blast)+
  show ?case
    apply (rule exI[of _ "?x#vs"], rule exI[of _ "join_resources ?L W"])
    using a r pair tail(4-6) cons.hyps(1) by (simp add: join_resources_def tv_payload_def)
qed

lemma tv_heapless:
  assumes "list_all (\<lambda>v. owners v = []) ws" "list_all (\<lambda>v. owners v = []) vs"
    and mem: "s = empty_memory\<lparr>stack_slots := map StackValue ws\<rparr>"
  shows "p4_memory_ok vs s \<and> p4_separated vs s"
proof -
  have none: "concat (map owners xs) = []" if "list_all (\<lambda>v. owners v = []) xs" for xs
    using that by (induction xs) simp_all
  have ok: "p4_memory_ok vs s" using none[OF assms(1)] none[OF assms(2)]
    by (simp add: mem empty_memory_def p4_memory_ok_def comp_def)
  have root: "owners v \<noteq> []" if "p4_moved s v h" for v h
    using that by induction auto
  have sep: "p4_separated vs s" using assms(2) root unfolding p4_separated_def list_all_iff by blast
  from ok sep show ?thesis by simp
qed

lemma tv_place_inputs [tv_coverage_rules]:
  assumes pack: "tv_pack ds rs ws"
  shows "\<exists>vs s. p4_scope ds vs s \<and> p4_calls rs vs s"
proof -
  let ?s = "empty_memory\<lparr>stack_slots := map StackValue ws\<rparr>"
  have slots: "stack_slots ?s = [] @ map StackValue ws" by simp
  obtain vs W where a: "p4_arguments ds ?s vs W" "p4_arguments rs ?s vs W"
    "resource_ok ?s W" and no: "list_all (\<lambda>v. owners v = []) vs"
    using tv_pack_places[OF pack slots] by blast
  show ?thesis using a tv_heapless[OF tv_pack_no_owners[OF pack] no refl]
    unfolding p4_scope_def p4_calls_def by blast
qed

lemma tv_place_ground [tv_coverage_rules]:
  "tv_pack ds rs ws \<Longrightarrow> \<exists>vs s. p4_calls ds vs s \<and> p4_calls rs vs s"
  using tv_place_inputs unfolding p4_scope_def by blast

lemmas [tv_coverage_rules] = tv_pack.intros

end
