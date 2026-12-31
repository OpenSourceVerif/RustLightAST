theory TV_Inline imports TV_Separated
begin

section \<open>Non-recursive single constructors with boolean fields\<close>
text \<open>Recover a field projection per argument from the datatype recursor.
  The outer constructor stays visible on symbolic inputs. Reprove the
  heapless relation and compare the range with the fixed call scope.\<close>

ML \<open>
structure TV_Inline =
struct
open TV_Forward
val check = TV_Certificate.require
fun flat ctxt enc =
 let
   val T = domain_type (fastype_of enc)
   val (owner,params) = dest_Type T
   val (info,recur,eqs) = TV_Derive.info ctxt T
   val (_,fields) = the_single info
   val _ = check (forall (fn U => U = @{typ bool}) fields) "non-scalar field"
   val sugar = #ctr_sugar (#fp_ctr_sugar (the (BNF_FP_Def_Sugar.fp_sugar_of ctxt owner)))
   val ctr = Const (fst (dest_Const (the_single (#ctrs sugar))),fold_rev (curry (op -->)) fields T)
   val xs = map_index (fn (i,U) => Free ("x"^string_of_int i,U)) fields
   val x = Free ("candidate",T)
   val pred = Free ("test",T --> @{typ bool})
   fun split q =
     let
       fun bind arg t = q (fst (dest_Free arg),fastype_of arg,t)
       val lhs = bind x (pred $ x)
       val rhs = fold_rev bind xs (pred $ list_comb (ctr,xs))
       val g = HOLogic.mk_Trueprop (HOLogic.mk_eq (lhs,rhs))
     in Goal.prove ctxt ["test"] [] g (fn {context,...} =>
          Metis_Tactic.metis_tac [] ATP_Problem_Generate.liftingN context [#exhaust sugar] 1) end
   val all = split HOLogic.mk_all
   val ex = split HOLogic.mk_exists
   val def = the_single (TV_Separated.def ctxt enc)
   val (_,rhs) = Logic.dest_equals (Thm.prop_of def)
   val body = Term.strip_abs_body (at 0 rhs)
   val p = at 0 body
   val n = at 1 body
   fun field arg =
     let val clause = fold_rev Term.lambda xs arg
         val read = Const (fst (dest_Const recur), fastype_of clause --> T --> @{typ bool}) $ clause
     in @{term VBool} $ (read $ x) end
   val f = Term.lambda x (@{term VCtor} $ p $ n $ HOLogic.mk_list @{typ rval} (map field xs))
   val goal = HOLogic.mk_Trueprop (Const (@{const_name heapless},
          fastype_of enc --> fastype_of f --> @{typ bool}) $ enc $ f)
   val rule = Goal.prove ctxt [] [] goal (fn {context,...} =>
      Clasimp.auto_tac (context addsimps
        (all::def::eqs @ @{thms heapless_def unique_ctor_def unique_cons_def shape_of_def rel_scalar_def})))
   val _ = TV_Certificate.symbolic [all,ex,rule]
   val ty = TV_Derive.adt p (map (#rust o TV_Derive.get [TV_Derive.bit]) params)
   val _ = writeln ("FLAT_FIELDS " ^ string_of_int (length fields))
 in ([all,ex],def::eqs,rule,ty) end
fun domain ctxt (splits,defs,_,_) goal =
 Goal.prove ctxt [] [] goal (fn {context,...} =>
   let val start = put_simpset HOL_basic_ss context addsimps
     (splits @ @{thms covers_shapes_def lfp_const set_eq_iff value_in_range mem_Collect_eq decode_bit})
   in simp_tac start 1 THEN
      Clasimp.auto_tac (context addsimps (defs @ @{thms realize_ctor realize_bit})) end)
fun inputs goal =
 let val c = conclusion goal
     val spec = at (if head c = "instance_refinement" then 4 else 3) c
     fun emit d r =
      if head d = "more_args" andalso head r = "more_reps"
        then (at 0 d,at 0 r) :: emit (at 1 d) (at 1 r)
      else if head d = "final_arg" andalso head r = "final_rep" then [(at 0 d,at 0 r)]
      else error "unrecognized field sequence"
 in if head spec = "owned_values" then distinct (op aconv o apply2 snd) (emit (at 0 spec) (at 1 spec)) else [] end

fun label source = Long_Name.base_name source ^ "_copy"

fun prepare source goal locale lthy =
 case inputs goal of
   [] => TV_Separated.prepare source goal locale lthy
 | xs =>
   let val tys = map (fn (_,enc) => #4 (flat lthy enc)) xs
       val ge = at 0 (conclusion goal)
       val (_,_,lthy') = TV_Separated.certify_static (label source) ([],ge,tys) lthy
   in lthy' end

fun derive ctxt source goal src tgt locale patterns =
 case inputs goal of
   [] => TV_Separated.derive ctxt source goal src tgt locale patterns
 | xs =>
   let
     fun build (d,enc) =
       let val data = flat ctxt enc
           val fam = HOLogic.mk_Trueprop (Const (@{const_name covers_shapes},
                fastype_of d --> fastype_of enc --> @{typ bool}) $ d $ enc)
       in (domain ctxt data fam,#3 data) end
     val (families,shapes) = split_list (map build xs)
     val _ = TV_Certificate.symbolic (families @ shapes)
     fun coverage context _ g =
       Goal.prove context [] [] g (fn {context,...} =>
         REPEAT_DETERM (resolve_tac context
           (@{thms owned_source owned_target final_covered extend_covered} @ families) 1))
     val links = Proof_Context.get_thms ctxt (label source)
     val ctx = ctxt delsimps TV_Task.equations ctxt source
   in TV_Task.derive_using (links,shapes) coverage ctx source goal src tgt locale patterns end
end
\<close>
end
