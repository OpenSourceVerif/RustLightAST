theory Library_Names imports RustLight_Semantics.RL_Validation
begin

text \<open>Record direct names in the checked library. This makes no inference
  about which target a source constant denotes.\<close>
definition library_names where
  "library_names files = do {
     c \<leftarrow> parse_crate (map (map_prod (map import_octets) import_octets) (library_files files));
     let ge = build_genv c;
     Some (map (\<lambda>(p,_). String.implode (path_text (symbols ge) p)) (fn_table ge)) }"

ML \<open>
val _ = let
  val run = @{code library_names}
  val base = Path.explode (getenv "NAMES")
  val octets = Rustlight_Import.octets
  fun row s = case space_explode "\t" s of [key,path] =>
    let val files = Rustlight_Import.inputs (Path.explode path)
          |> map (fn (ps,f) => (map octets ps,octets (File.read f)))
        val names = the (run files)
    in File.append (base + Path.basic "out.tsv") (space_implode "\t" (key :: names) ^ "\n") end
   | _ => error "bad library record"
in List.app row (File.read_lines (base + Path.basic "in.tsv")) end
\<close>
end
