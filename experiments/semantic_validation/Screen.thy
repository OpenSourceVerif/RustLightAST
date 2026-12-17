theory Screen
imports RustLight_Semantics.RL_Validation
begin
definition check_fn_probe :: "genv \<Rightarrow> (path_id \<times> fn_decl) \<Rightarrow> String.literal \<times> integer" where
  "check_fn_probe ge row = (case row of (p, FnDecl _ _ sig b) \<Rightarrow> (let
     gs = (case sig of FnSig _ gs _ _ _ \<Rightarrow> gs);
     ts = replicate (length (formal_ids gs)) TyBool;
     status = (if \<not> allowed_signature ge (fn_module ge p) (zip (formal_ids gs) ts) None sig then 2
               else if prepare_instance ge p ts = None then 1 else 0)
    in (String.implode (path_text (symbols ge) p),status)))"
definition screen :: "(integer list list \<times> integer list) list \<Rightarrow> (String.literal \<times> integer) list" where
  "screen ss = (case parse_crate (map (map_prod (map import_octets) import_octets) ss) of None \<Rightarrow> []
    | Some c \<Rightarrow> (let ge = build_genv c in map (check_fn_probe ge) (fn_table ge)))"
ML \<open>
local
  val run = @{code screen}
  val results = Path.explode "screen.tsv"
  val _ = File.write results ""
  fun row dir =
    let
      val files = Rustlight_Import.inputs (File.full_path (Resources.master_directory @{theory}) (Path.explode ("originals/"^dir)))
           |> map (fn (ps,file) => (map Rustlight_Import.octets ps, Rustlight_Import.octets (File.read file)))
      val _ = writeln ("Checking " ^ dir)
      fun record (name,tag) =
         File.append results (space_implode "\t" [dir,name,string_of_int tag] ^ "\n")
    in List.app record (run files) end
in val _ = List.app row (filter (String.isSubstring "_stage") (File.read_lines (Path.explode "suite/manifest"))) end
\<close>
end
