theory Check_Recursion imports RustLight_Semantics.RL_Validation
begin

text \<open>Compare finite evaluator bounds independently of the native stack
  limit. Neither observation is an ordinary Rust panic or a proof of divergence.\<close>

definition recursion_observations where
  "recursion_observations files m n = do {
     c \<leftarrow> parse_crate (map (map_prod (map import_octets) import_octets) (library_files files));
     let ge = build_genv c;
     md \<leftarrow> lookup_symbol (symbols ge) (import_octets m);
     f \<leftarrow> lookup_symbol (symbols ge) (import_octets n);
     (_,_,_,ps,t,_) \<leftarrow> prepare_instance ge [md,f] [];
     if \<not> check_definitions ge \<or> ps \<noteq> [] \<or> t \<noteq> TyBool then None
     else Some (map (\<lambda>k. case fst (run (eval_call k ge [md,f] []) empty_memory) of
         ResTimeout \<Rightarrow> STR ''timeout'' | ResStuck \<Rightarrow> STR ''stuck'' | ResPanic \<Rightarrow> STR ''panic''
         | ResVal _ \<Rightarrow> STR ''value'' | _ \<Rightarrow> STR ''other'') [64,256,1024]) }"

ML \<open>
val _ = let
  val run = @{code recursion_observations}
  val base = Path.explode (getenv "GENERAL_DIR")
  val octets = Rustlight_Import.octets
  fun report line = case space_explode "\t" line of [stage, src, m, n, _, _] =>
    let val files = Rustlight_Import.inputs (Path.explode src)
          |> map (fn (ps,f) => (map octets ps,octets (File.read f)))
        val result = the (run files (octets m) (octets n))
        val _ = File.append (base + Path.basic "limits.tsv") (space_implode "\t" (stage::result) ^ "\n")
    in if result = replicate 3 "timeout" then () else error "different finite observation" end
   | _ => error "missing stack observation"
  val rows = File.read_lines (base + Path.basic "stack.tsv")
in if length rows = 2 then List.app report rows else error "expected two stage records" end
\<close>
end
