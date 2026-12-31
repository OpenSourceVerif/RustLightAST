theory TV_Resolve
  imports "RustLight_TV.TV_Next" "RustLight_TV.TV_Interface"
begin
ML \<open>
structure TV_Resolve =
struct
fun certify_instances env modname entries ctxt =
 let
  val names = map fst entries
  val _ = if null names orelse has_duplicates (op =) names then error "Expected distinct entry names" else ()
  val args = map (HOLogic.mk_list @{typ ty} o snd) entries
  val g = Syntax.read_term ctxt env
  val paths = HOLogic.mk_list @{typ "string list"}
    (map (fn n => HOLogic.mk_list @{typ string} (map HOLogic.mk_string [modname,n])) names)
  val lookup = @{term "\<lambda>(g::genv) ns. map (\<lambda>n. the (lookup_symbol (symbols g) (source_bytes n))) ns"}
  val quote = @{term "\<lambda>g ps ts. map (\<lambda>(p,xs). (p, map_option snd (prepare_call g p xs))) (zip ps ts)"}
  val query = quote $ g $ (@{term "map :: (string list \<Rightarrow> path_id) \<Rightarrow> string list list \<Rightarrow> path_id list"} $ (lookup $ g) $ paths)
    $ HOLogic.mk_list @{typ "ty list"} args
  val rows = HOLogic.dest_list (Code_Evaluation.dynamic_value_strict ctxt query)
  fun equation ((name,ns),ts) row =
    let val (path,result) = HOLogic.dest_prod row
        val decl = case result of Const (@{const_name Some},_) $ body => body
          | _ => error ("prepare_call rejected " ^ modname ^ "." ^ name ^ " at " ^ Syntax.string_of_term ctxt ts)
        val symbols = @{term "\<lambda>(g::genv) ns p. map (\<lambda>n. lookup_symbol (symbols g) (source_bytes n)) ns = map Some p"} $ g $ ns $ path
        val call = HOLogic.mk_eq (@{term prepare_call} $ g $ path $ ts,
          let val t = HOLogic.mk_prod (g,decl) in Const (@{const_name Some}, fastype_of t --> Type (@{type_name option},[fastype_of t])) $ t end)
    in HOLogic.mk_conj (symbols,call) end
  val goal = HOLogic.mk_Trueprop (HOLogic.mk_conj (@{term check_definitions} $ g,
    foldr1 HOLogic.mk_conj (map2 equation ((names ~~ HOLogic.dest_list paths) ~~ args) rows))) |> Envir.beta_norm
  val cert = Goal.prove ctxt [] [] goal (fn {context,...} =>
    CONVERSION (Code_Runtime.dynamic_holds_conv context) 1 THEN resolve_tac context [@{thm TrueI}] 1)
  fun split [_] th = [th]
    | split (_::xs) th = (th RS @{thm conjunct1}) :: split xs (th RS @{thm conjunct2})
    | split [] _ = []
  fun note (n,th) = Local_Theory.note ((Binding.name n,[]),[th]) #> snd
  fun entry (n,th) lthy =
    let val prepared = th RS @{thm conjunct2}
        val _ = writeln ("LINK " ^ n ^ " " ^ Thm.string_of_thm lthy prepared)
    in lthy |> note (n ^ "_symbols",th RS @{thm conjunct1}) |> note (n ^ "_prepared",prepared) end
 in ctxt |> note ("definitions_checked",cert RS @{thm conjunct1})
    |> fold entry (names ~~ split names (cert RS @{thm conjunct2})) end
fun certify env modname names = certify_instances env modname (map (fn n => (n,[])) names)
end
\<close>
end
