theory TV_Construct_Exit
  imports TV_Construct TV_Heap_Exit TV_Box_Result
begin

text \<open>Discharge a computed postcondition after evaluating a constructor.
  The visible stack suffix is determined by the execution. Its size is not
  a parameter of the method.\<close>

lemma retire_suffix:
 "(\<exists>m. xs = replicate m StackDead) \<longleftrightarrow> (\<forall>x\<in>set xs. x=StackDead)"
proof
 assume "\<exists>m. xs = replicate m StackDead"
 then show "\<forall>x\<in>set xs. x=StackDead" by (auto split: if_splits)
next
 assume h: "\<forall>x\<in>set xs. x=StackDead"
 have "xs = replicate (length xs) StackDead" using h by (induction xs) auto
 then show "\<exists>m. xs = replicate m StackDead" by blast
qed

lemma release_field:
 "drop_value (VCtor p n [v]) s = drop_value v s"
 by (simp only: drop_value_def ctor_release fold.simps comp_apply id_apply)

lemma read_heap_suffix:
 assumes "Option.bind (root_value s r) (project_value ps) = Some x"
 shows "Option.bind (root_value (s\<lparr>heap_cells := heap_cells s @ cs\<rparr>) r) (project_value ps) = Some x"
 using assms by (cases r) (auto simp: nth_append split: if_splits)

lemma read_both_suffix:
 assumes "Option.bind (root_value s r) (project_value ps) = Some x"
 shows "Option.bind (root_value (s\<lparr>heap_cells := heap_cells s @ cs, stack_slots := stack_slots s @ slots\<rparr>) r) (project_value ps) = Some x"
 using assms by (cases r) (auto simp: nth_append split: if_splits)

lemma cell_after:
 "at_nat (xs @ y # ys) (length xs) = Some y" by simp

context peano_layout
begin
lemma via_suffix:
 "rep s F x n \<Longrightarrow> rep (s\<lparr>heap_cells:=heap_cells s @ cs\<rparr>) F x n"
 by (rule rep_append_cells, assumption, simp)
lemma next_outside:
 "rep s F x n \<Longrightarrow> heap_root (length (heap_cells s)) \<notin> F"
 by (metis rep_bound less_irrefl)
end

ML \<open>
structure TV_Construct_Exit =
struct
fun calc layout defs ctxt =
 let
  fun localize th = th OF [layout]
  val base = (ctxt delsimps @{thms at_nat.simps} |> Splitter.del_split @{thm if_split})
  val init = base addsimps (defs @ map localize @{thms peano_layout.rep_step peano_layout.rep_zero_iff peano_layout.rep_stack_iff} @
    @{thms parameter_memory_def cleanup_from_def retire_from_def numeral_eq_Suc box_effect_def fresh_heap_def retire_suffix release_field cell_after})
  fun post {context,prems,...} =
   let
    val prems = filter (fn th => Thm.nprems_of th = 0) prems
    val carry = Config.get context TV_Heap_Exit.carry
    fun derive rule xs = map_filter (fn th => try (fn () => rule OF [th]) ()) xs
    val ext = if carry then derive (localize @{thm peano_layout.via_suffix}) prems else []
    val reads = if carry then derive @{thm read_heap_suffix} prems @ derive @{thm read_both_suffix} prems @
       derive @{thm dispatch_read_append} prems else []
    val facts = reads @
      derive (localize @{thm peano_layout.rep_key}) (prems@ext) @
      derive (localize @{thm peano_layout.next_outside}) prems @
      derive (localize @{thm peano_layout.drop_exact}) (prems@ext)
    val ss = (Simplifier.add_cong @{thm if_cong} context delsimps @{thms at_nat.simps} |> Splitter.del_split @{thm if_split})
       addsimps (facts @ @{thms cells_prefix cell_after})
   in simp_tac ss 1 end
 in asm_full_simp_tac init THEN_ALL_NEW Subgoal.FOCUS post ctxt end

(* Outputs without a registered numeric representation can use the same
   structural evaluation. Unfold only the supplied postcondition and
   constructor equations, then transport any successful projections. *)
fun plain defs ctxt =
 let
  val init = ctxt addsimps (defs @ @{thms parameter_memory_def cleanup_from_def retire_from_def
    numeral_eq_Suc box_effect_def fresh_result_def retire_suffix})
  fun after ({context,prems,...}:Subgoal.focus) =
   let val reads = if not (Config.get context TV_Heap_Exit.carry) then [] else
         map_filter (fn x => try (fn () => @{thm dispatch_read_append} OF [x]) ()) prems
   in simp_tac (context addsimps reads) 1 end
 in asm_full_simp_tac init THEN_ALL_NEW Subgoal.FOCUS after ctxt end

fun finish links ctxt =
 (case TV_Heap_Exit.layouts ctxt of
   [layout] => TV_Construct.step links ctxt THEN'
     calc layout (Named_Theorems.get ctxt \<^named_theorems>\<open>tv_exit_defs\<close>) ctxt
 | [] => TV_Construct.step links ctxt THEN'
     plain (Named_Theorems.get ctxt \<^named_theorems>\<open>tv_exit_defs\<close>) ctxt
 | _ => K no_tac)

fun prove (prep,patterns,links) ctxt =
  TV_Resource_Entry.start (prep,[]) ctxt THEN'
    (TV_Match_Dispatch.cases patterns ctxt THEN_ALL_NEW (TRY o SOLVED' (finish links ctxt)))
end
\<close>

method_setup tv_construct_exit = \<open>Attrib.thm -- Attrib.thms --| Scan.lift (Args.$$$ ":") -- Attrib.thms >>
  (fn ((prep,pats),links) => fn ctxt =>
    SIMPLE_METHOD' (TV_Construct_Exit.prove (prep,pats,links) ctxt))\<close>
end
