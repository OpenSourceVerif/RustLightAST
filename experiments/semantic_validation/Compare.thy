theory Compare
  imports RustLight_Semantics.RL_Validation
begin
ML \<open>
local
  val run = @{code validate_closed}
  val results = Path.explode "formal.tsv"
  val _ = File.write results ""
  fun row dir =
    let
      val files = Rustlight_Import.inputs (File.full_path (Resources.master_directory @{theory}) (Path.explode ("suite/"^dir)))
           |> map (fn (ps,file) => (map Rustlight_Import.octets ps, Rustlight_Import.octets (File.read file)))
      val names = File.read_lines (Path.explode ("suite/" ^ dir ^ "/names"))
      val _ = writeln ("Checking " ^ dir)
      val obs = run 512 files (map Rustlight_Import.octets names)
      fun record (name,(tag,(v,c))) =
         File.append results (space_implode "\t" [dir,name,string_of_int tag,string_of_int v,Bool.toString c] ^ "\n")
    in List.app record (names ~~ the_default (replicate (length names) (19,(0,false))) obs) end
in val _ = List.app row (File.read_lines (Path.explode "suite/manifest")) end
\<close>
end
