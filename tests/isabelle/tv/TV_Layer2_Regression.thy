theory TV_Layer2_Regression
  imports "RustLight_TV.TV_Interface" "RustLight_TV.TV_Composition" "RustLight_TV.TV_Next"
begin

section \<open>Negative cases for permissions, heap kinds and aliasing\<close>

lemma mut_keeps_shared:
  "shared (loan Mut p (rooted b (shared_places G))) = G"
  "borrowed_mut (loan Mut p (rooted b (shared_places G))) = {p,b}"
  by (auto simp: rooted_def join_resources_def exclusive_def)

lemma duplicate_box_rejected:
  "\<not> compatible (rooted p W) (rooted p Z)"
  by (auto simp: compatible_def rooted_def join_resources_def dependencies_def exclusive_def separated_def)

lemma moved_value_unavailable:
  assumes wf: "wf_rel R" "stable_resources A" and r: "located R A s p W v x"
    and priv: "\<not> shared_root s p"
    and run: "run (move_place p) s = (ResVal v,t)"
  shows "\<not> (\<exists>F y. rel_at R t F p y)"
proof -
  obtain u where "run (move_place p) s = (ResVal v,u)" "\<not> readable u p"
    by (rule move_located[OF wf r priv]) assumption+
  with run show ?thesis by (auto simp: rel_at_def readable_iff observes_read)
qed

lemma shared_cell_is_not_box:
  "at_nat (heap_cells s) h = Some (RcValue (Suc n) w) \<Longrightarrow> \<not> rel_box R s F (VBox h) x"
  by (simp add: box_iff strong_count_def del: at_nat.simps)

context peano_layout
begin

lemma cyclic_input_rejected:
  assumes loop: "at_nat (heap_cells s) h = Some (BoxValue (VCtor adt suc [VBox h]))"
  shows "\<not> legal_nat s (VCtor adt suc [VBox h])"
proof
  assume "legal_nat s (VCtor adt suc [VBox h])"
  then obtain n F where r: "rep s F (VCtor adt suc [VBox h]) n" using legal_iff by blast
  have "heap_root h \<in> F" using r by (cases n) (auto simp: rep_zero_iff rep_step)
  with no_cycle[OF r loop] show False by contradiction
qed

lemma wrong_kind_rejected:
  "at_nat (heap_cells s) h = Some (RcValue (Suc n) v) \<Longrightarrow>
    \<not> legal_nat s (VCtor adt suc [VBox h])"
  unfolding legal_iff
  by (intro notI, elim exE, rename_tac m F, case_tac m)
     (auto simp: rep_zero_iff rep_step simp del: at_nat.simps)

end

section \<open>The same caller against both generated Fun modules\<close>

text \<open>Stage 1 explicitly clones the two handles and the argument. Stage 2
  transfers the handles. The second callback captures a boolean. With a
  true capture the functions do not commute, exposing reversed call order.\<close>

external_file "../../fixtures/tv/comp_stage1.rs"
external_file "../../fixtures/tv/comp_stage2.rs"
external_file "../../fixtures/tv/comp_driver.rs"

local_setup \<open>fn lthy =>
  let
    val dir = Resources.master_directory (Proof_Context.theory_of lthy)
    fun read n = File.read (Path.append dir (Path.explode ("../../fixtures/tv/comp_" ^ n ^ ".rs")))
    fun fixture n =
      Local_Theory.define ((Binding.name ("comp_" ^ n), NoSyn),
          ((Binding.name ("comp_" ^ n ^ "_def"), []), HOLogic.mk_string (read n ^ read "driver"))) #> snd
  in lthy |> fixture "stage1" |> fixture "stage2" end\<close>

declare comp_stage1_def[code] comp_stage2_def[code]

definition comp_check where
  "comp_check src = (case parse_crate [([],source_bytes src)] of None \<Rightarrow> False | Some c \<Rightarrow>
    (let ge = build_genv c in case lookup_symbol (symbols ge) (source_bytes ''check_comp'') of
       None \<Rightarrow> False | Some p \<Rightarrow> list_all (\<lambda>(b,d).
         let (r,t) = run (eval_call_with_types 256 ge [p] [] [VBool b,VBool d]) empty_memory
         in r = ResVal (VTuple [VBool (\<not> (d \<or> b)),VBool (\<not> (d \<or> \<not> b))]) \<and>
            list_all (\<lambda>slot. slot = StackDead) (stack_slots t) \<and>
            heap_cells t = [HeapDead,HeapDead,HeapDead])
         [(True,False),(False,False),(True,True),(False,True)]))"

lemma generated_comp: "comp_check comp_stage1 \<and> comp_check comp_stage2"
  by eval

end
