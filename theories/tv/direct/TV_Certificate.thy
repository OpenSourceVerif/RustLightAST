theory TV_Certificate
imports "RustLight_TV_Rel.TV_Relational"
begin

text \<open>Check the exact, closed target from an independent task description.
  Check the actual dependency graph, not all facts visible in the context.
  Front-end evaluation is admitted only behind explicitly supplied link facts.\<close>

ML \<open>
structure TV_Certificate =
struct
val dependency_prefixes = Attrib.setup_config_string \<^binding>\<open>tv_dependency_prefixes\<close> (K "")
fun require b msg = if b then () else error msg
fun same expected th = Thm.prop_of th aconv expected
fun closed th = null (Thm.hyps_of th) andalso Thm.nprems_of th = 0 andalso
   null (Thm.tpairs_of th) andalso not (Thm_Deps.has_skip_proof [th])
fun symbolic ths =
  require (null (Thm_Deps.all_oracles ths) andalso forall (null o Thm.hyps_of) ths)
    "untrusted symbolic derivation"
fun check ctxt label expected links forbidden th =
 let
   val _ = require (closed th andalso same expected th) ("wrong or open target " ^ label)
   val thy = Proof_Context.theory_of ctxt
   val _ = require (forall closed links) "open front-end theorem"
   val _ = require (forall (fn ((n,_),_) => n = "Code_Generator.holds_by_evaluation")
     (Thm_Deps.all_oracles (th::links))) "unexpected oracle"
   fun mentions t = Term.exists_subterm
      (fn Const (name,_) => member (op =) forbidden name | _ => false) t
   val seen = Unsynchronized.ref Intset.empty
   val names = Unsynchronized.ref Symtab.empty
   val boundary = Unsynchronized.ref Symtab.empty
   fun visit (Proofterm.PBody {oracles,thms,...}) =
    (require (null oracles) ("evaluation outside admitted links in " ^ label);
     List.app node thms)
   and node (pair as (id,n)) =
    if Intset.member (!seen) id then () else
    let
      val _ = seen := Intset.insert id (!seen)
      val prop = Proofterm.thm_node_prop n
      val name = case Global_Theory.lookup_thm_id thy (Proofterm.thm_id pair) of
         SOME ((s,_),_) => s | NONE => fst (Proofterm.thm_node_name n)
      val _ = require (not (mentions prop)) ("forbidden dependency " ^ name)
      val _ = if name = "" then () else names := Symtab.update (name,()) (!names)
    in if exists (fn link => Thm.prop_of link aconv prop) links
       then boundary := Symtab.update (name,()) (!boundary)
       else visit (Future.join (Proofterm.thm_node_body n))
    end
   val _ = visit (Thm.proof_body_of (Thm.transfer thy th))
   val _ = require (not (null (Symtab.keys (!boundary)))) ("missing link for " ^ label)
   val configured = String.tokens Char.isSpace (Config.get ctxt dependency_prefixes)
   val relevant = filter (fn name => exists (fn p => String.isPrefix p name)
     (configured @ ["TV_","L1_","L2_","NatFacts.","Booleans_Test.","BasicDef_Test.","Pair_","Target_","Pack_"]))
     (Symtab.keys (!names))
   val _ = writeln (space_implode "\t" ["AUDIT",label,string_of_int (Intset.size (!seen)),
        commas (Symtab.keys (!boundary)),commas relevant])
 in () end
end
\<close>
end
