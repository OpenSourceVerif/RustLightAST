theory Compare_Library
  imports RustLight_Semantics.RL_Validation
begin

ML \<open>
local
  val execute = @{code validate_library_batch}
  val results = Path.explode "formal.tsv"
  val _ = File.write results ""
  fun check dir =
    let
      val src = Path.explode ("suite/" ^ dir)
      val bytes = Rustlight_Import.octets
      val files = Rustlight_Import.inputs src
        |> map (fn (ps,f) => (map bytes ps, bytes (File.read f)))
      val names = File.read_lines (Path.append src (Path.basic "names"))
      val _ = writeln dir
      val obs = execute 512 files (map bytes names)
      fun row (name,(tag,(value,clean))) =
        space_implode "\t" [dir,name,string_of_int tag,string_of_int value,Bool.toString clean] ^ "\n"
      val outcomes = the_default (replicate (length names) (19,(0,false))) obs
    in File.append results (implode (map row (names ~~ outcomes))) end
in val _ = List.app check (File.read_lines (Path.explode "suite/manifest")) end
\<close>

end
