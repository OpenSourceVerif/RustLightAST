theory Library_Check
  imports RustLight_Semantics.RL_Validation
begin

text \<open>Preserve the strict result. Run a second, separately labelled pass
  using the existing library view only when a module is disabled by cfg(test).
  Only paths whose content is exactly one such module can be affected.\<close>

definition check_library_view :: "(integer list list \<times> integer list) list \<Rightarrow>
   bool list \<times> (bool \<times> bool) option \<times> (bool \<times> bool) option" where
  "check_library_view files = (let
     profile = (\<lambda>fs. map_option (\<lambda>c. (True,check_definitions (build_genv c)))
             (parse_crate (map (map_prod (map import_octets) import_octets) fs)));
     ds = map (\<lambda>(_,bs). disabled_test_module (import_octets bs)) files;
     strict = profile files
   in (ds, strict, if list_ex id ds then profile (library_files files) else strict))"

ML \<open>
local
  val run = @{code check_library_view}
  val octets = Rustlight_Import.octets
  val out = Path.explode (getenv "LIBRARY_OUT")
  fun report NONE = "parse_failed" | report (SOME (_,true)) = "defined"
    | report (SOME (_,false)) = "definitions_failed"
  fun test line = case space_explode "\t" line of
    [key,dir] =>
      let val files = Rustlight_Import.inputs (Path.explode dir)
          val raw = map (fn (ps,f) => (map octets ps,octets (File.read f))) files
          val (flags,(strict,lib)) = run raw
          val skipped = map_filter (fn ((_,f),d) => if d then SOME (Path.implode (Path.base f)) else NONE)
            (files ~~ flags)
      in File.append out (space_implode "\t" [key,report strict,report lib,commas skipped] ^ "\n") end
    | _ => error "Invalid package"
in
  val _ = File.write out ""
  val _ = List.app test (File.read_lines (Path.explode (getenv "LIBRARY_JOBS")))
end
\<close>
end
