theory TV_Automation_Test
imports TV_Cases TV_Derive_Link TV_Fixed "RustLight_TV_Direct.TV_Forward_Test"
begin

datatype flag_pair = PairOfBits bool bool
datatype 'a trail = Tip | Extend 'a "'a trail" | Join "'a trail" "'a trail"

rust_import example = "sample"
definition example_env where "example_env = build_genv example"
local_setup \<open>TV_Derive_Link.setup "example_env" "sample"
  [("flag_rep",@{typ flag_pair}), ("trail_rep",@{typ "flag_pair trail"})]\<close>

lemma duplicate_labels:
  "\<not> enum_layout g p t [n,n] args"
  by (simp add: enum_layout_def)
lemma inconsistent_field:
  assumes "ctor_for g (p @ [tag]) t = Some (FTuple fs,[TyBool],t)"
  shows "\<not> enum_layout g p t [tag] [[TyBox TyBool]]"
  using assms by (simp add: enum_layout_def)

fun tally where
 "tally Tip = (0::nat)"
| "tally (Extend x t) = Suc (tally t)"
| "tally (Join l r) = tally l + tally r"
fun twice where
 "twice Tip = (0::nat)"
| "twice (Extend x t) = 2 + twice t"
| "twice (Join l r) = twice l + twice r"
definition inv where "inv t \<longleftrightarrow> twice t = 2 * tally t"
lemma inv_tip: "inv Tip" by (simp add: inv_def)
lemma inv_extend: "inv t \<Longrightarrow> inv (Extend x t)" by (simp add: inv_def)
lemma inv_join: "inv t \<Longrightarrow> inv u \<Longrightarrow> inv (Join t u)" by (simp add: inv_def distrib_left)
lemma by_cases: "inv t"
  by (tv_induct nat.induct trail.induct : inv_tip inv_extend inv_join : tally.simps)
lemma reports_one:
  fixes t :: "'a trail"
  assumes missing: "\<And>(l :: 'a trail) r. inv l \<Longrightarrow> inv r \<Longrightarrow> inv (Join l r)"
  shows "inv t"
  apply (tv_induct_gaps nat.induct trail.induct : inv_tip inv_extend : tally.simps)
  by (rule missing, assumption+)

context
 fixes ge :: genv and p m :: path_id and a b :: sym_id
 assumes prep: "prepare_call ge p [] = Some (ge,m,[],
    [(PVar Shared (Local a (AstIndex 0)),TyBool),
     (PVar Shared (Local b (AstIndex 1)),TyBool)],flag_body a b)"
begin
lemma fixed_forward:
 "validates_entry ge p (scalar_calls flag_args) (\<lambda>(a,b). flag_source a b) (scalar_spec flag_args)"
 by (fixed_fwd prep flag_source_def)
lemma fixed_backward:
 "validates_entry ge p (scalar_calls flag_args) (\<lambda>(a,b). flag_source a b) (scalar_spec flag_args)"
 by (fixed_wp prep flag_source_def)
end

ML \<open>
TV_Certificate.symbolic @{thms flag_rep_exclusive trail_rep_exclusive by_cases
  duplicate_labels inconsistent_field fixed_forward fixed_backward}
\<close>
end
