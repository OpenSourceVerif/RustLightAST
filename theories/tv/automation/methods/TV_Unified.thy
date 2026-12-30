theory TV_Unified
imports TV_Callback TV_Domain_Entry "RustLight_TV_Direct.TV_Forward_Method" "RustLight_TV_Direct.TV_Forward_Match"
begin

text \<open>Run from the execution proposition. The legacy scalar and constructor
  rules derive a stronger statement that already includes target coverage.
  Extract only execution here. Both coverage facts are checked separately.\<close>
lemma project_execution:
  "validates_entry g p C f S \<Longrightarrow> fn_refinement g p f S"
  by (simp add: validates_entry_def)

ML \<open>
structure TV_Unified =
struct
val exits = Attrib.setup_config_bool \<^binding>\<open>tv_combine_exit\<close> (K true)
val reuse = Attrib.setup_config_bool \<^binding>\<open>tv_combine_reuse\<close> (K true)
type facts = {prep: thm, equations: thm list, patterns: thm list, links: thm list,
              items: thm list, api: thm list, legal: thm list, laws: thm list,
              exact: thm list, specs: thm list, shapes: thm list, locale: string}
fun plain mode pack ({prep,equations,patterns,links,items,api,legal,laws,exact,specs,shapes,locale}:facts) ctxt =
 let
   val project = resolve_tac ctxt @{thms project_execution}
   val scalar = TV_Forward.bool_tac mode prep equations ctxt
   val matching = TV_Match.match_tac mode prep equations ctxt
   val owned = case patterns of [layout] =>
       if locale="" then K no_tac else TV_Owned_Method.tactic mode pack (((locale,prep),layout),equations) ctxt
     | _ => K no_tac
   fun simple i = SUBGOAL (fn (goal,j) =>
     let val c = TV_Forward.conclusion goal
         val spec = TV_Forward.head (TV_Forward.at 3 c)
         val run =
           if spec="scalar_spec" andalso can (fn h => @{thm scalar_call} OF [h]) prep then scalar
           else if spec="case_spec" andalso can (fn h => @{thm return_call} OF [h]) prep then matching
           else owned
     in SOLVED' (project THEN' run) j end) i
   val has_transfer = exists (Term.exists_subterm (fn Const (s,_) => s = @{const_name transfer_result}
        | _ => false) o Thm.concl_of) specs
   val available = if Config.get ctxt reuse then specs else []
   val rich = case (legal,laws,exact) of
       ([input],[law],[uniq]) =>
         let val arg = (prep,patterns,links,items,api,input,law)
         in if has_transfer orelse (null specs andalso not (null (TV_Heap_Exit.layouts ctxt))) then TV_Consume.prove (arg,uniq,available) ctxt
            else TV_Product_Exit.prove (arg,uniq,available,shapes) ctxt end
     | _ => K no_tac
   val exit = TV_Heap_Exit.prove (prep,patterns,equations) ctxt
   val next = TV_Construct_Exit.prove (prep,patterns,links) ctxt
   val resource = if Config.get ctxt exits then [rich,exit,next] else
     [TV_Resource_Entry.start (prep,links) ctxt THEN'
        TV_Match_Dispatch.cases patterns ctxt]
 in FIRST' ([simple] @ resource @ [TV_Resource_Entry.start (prep,links) ctxt,
             TV_Resource_Entry.entry (prep,[]) ctxt]) end

fun prove mode pack (facts as {prep,equations,links,shapes,...}:facts) ctxt = SUBGOAL (fn (goal,i) =>
 let
   val c = TV_Forward.conclusion goal
   val typed = TV_Forward.head c = "instance_refinement"
   val spec = TV_Forward.at (if typed then 4 else 3) c
   val factory = TV_Forward.head spec = "interface" andalso
      TV_Forward.head (TV_Forward.at 2 spec) = "callable_output" andalso
      member (op =) [("owned_calls","owned_inputs"),("binary_calls","binary_inputs")]
        (TV_Forward.head (TV_Forward.at 0 spec),TV_Forward.head (TV_Forward.at 1 spec))
   val domain = factory orelse member (op =) ["owned_values","mixed_values"] (TV_Forward.head spec) orelse
     (TV_Forward.head spec = "interface" andalso
      TV_Forward.head (TV_Forward.at 0 spec) = "ref_scope" andalso
      TV_Forward.head (TV_Forward.at 1 spec) = "ref_input" andalso
      Term.exists_subterm (fn Const (name,_) => name = @{const_name TV_Shape_Domain.belongs}
        | _ => false) (TV_Forward.at 0 spec))
   val values = if Config.get ctxt exits then TV_Instance_Value.prove mode prep equations ctxt
                else resolve_tac ctxt [@{thm pure_entry} OF [prep]]
 in
   if domain then TV_Domain_Entry.prove mode (Config.get ctxt exits)
       typed prep equations links shapes ctxt i
   else if typed andalso TV_Forward.head (TV_Forward.at 4 c) = "callback_spec"
   then (if Config.get ctxt exits then TV_Callback.prove prep equations ctxt
         else resolve_tac ctxt [@{thm callback_entry} OF [prep]]) i
   else if typed andalso TV_Forward.head spec = "shared_values" then
     (if Config.get ctxt exits then TV_Domain_Entry.shared mode prep equations ctxt
      else resolve_tac ctxt [@{thm shared_entry} OF [prep]]) i
   else if typed then values i
   else if TV_Forward.head c = "fn_refinement" andalso
           TV_Forward.head (TV_Forward.at 3 c) = "pure_values"
   then (resolve_tac ctxt [@{thm instance_empty} RS @{thm iffD1}] THEN' values) i
   else plain mode pack facts ctxt i
 end)
end
\<close>

text \<open>The first argument is a checked call preparation. Each following
  group has a fixed role. The optional locale identifies the interpretation
  of the Peano constructor rules. Empty groups are allowed.\<close>
method_setup tv_unified = \<open>
 let val group = Scan.lift (Args.$$$ ":") |-- Scan.optional Attrib.thms []
 in Attrib.thm -- Scan.optional (Scan.lift (Args.$$$ "in" |-- Parse.name)) "" --
     group -- group -- group -- group -- group -- group -- group -- group -- group -- group >>
   (fn (((((((((((prep,locale),equations),patterns),links),items),api),legal),laws),exact),specs),shapes) => fn ctxt =>
     SIMPLE_METHOD' (TV_Unified.prove TV_Forward.Pair false
       {prep=prep,locale=locale,equations=equations,patterns=patterns,links=links,items=items,api=api,
        legal=legal,laws=laws,exact=exact,specs=specs,shapes=shapes} ctxt))
 end\<close>
end
