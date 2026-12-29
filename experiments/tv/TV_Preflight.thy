theory TV_Preflight imports "RustLight_TV_Direct.TV_Resolve"
begin

text \<open>Evaluate only. No specialization, proofs, or interpretation of interface types.\<close>
definition preflight_path :: "genv \<Rightarrow> integer list \<times> integer list \<Rightarrow> bool" where
  "preflight_path ge names =
    (case (lookup_symbol (symbols ge) (import_octets (fst names)),
           lookup_symbol (symbols ge) (import_octets (snd names))) of
       (Some m, Some f) \<Rightarrow> function_context ge [m,f] \<noteq> None
     | _ \<Rightarrow> False)"

definition preflight_probe :: "(integer list list \<times> integer list) list \<Rightarrow> bool \<Rightarrow>
    (integer list \<times> integer list) list \<Rightarrow> (bool \<times> bool list) option" where
  "preflight_probe sources full names =
     map_option (\<lambda>pkg. if full then
       (let ge = build_genv pkg in (check_definitions ge, map (preflight_path ge) names))
       else (False, []))
      (parse_crate (map (map_prod (map import_octets) import_octets) sources))"

ML \<open>
val _ = let
  val run = @{code preflight_probe}
  val octets = Rustlight_Import.octets
  val out = Path.explode (getenv "TV_OUT")
  fun single (m,p) = (map octets m, octets (File.read p))
  fun entry line = case space_explode "\t" line of
      [m,f] => (octets m, octets f)
    | _ => error ("invalid entry " ^ quote line)
  fun table pkg entries =
    let
      val modules = Rustlight_Import.inputs (Path.explode pkg)
      val raw_sources = map single modules
      val lines = File.read_lines (Path.explode entries)
      val names = map entry lines
      val answer = run raw_sources true names
      fun tab xs = space_implode "\t" xs ^ "\n"
      val (checked, paths) = case answer of
          SOME (c, values) => (Bool.toString c, map Bool.toString values)
        | NONE => ("na", map (K "na") names)
      val statuses = [tab ["parse", Bool.toString (is_some answer)], tab ["definitions", checked]]
      val bindings = map2 (fn line => fn b => tab ["path",line,b]) lines paths
      val extra = if is_some answer then [] else map2 (fn (_,f) => fn src =>
        tab ["file", File.platform_path f, Bool.toString (is_some (run [src] false []))]) modules raw_sources
    in implode (statuses @ bindings @ extra) end
  fun process line = case space_explode "\t" line of
      [id,pkg,entries] =>
        let
          fun path ext = Path.append out (Path.basic (id ^ ext))
          fun clear f = if File.exists f then File.rm f else ()
          val _ = List.app (clear o path) [".error",".tsv",".tmp"]
          val _ = writeln ("TV_BEGIN " ^ id)
        in case Exn.capture (fn () => table pkg entries) () of
             Exn.Res content =>
               (File.write (path ".tmp") content;
                OS.FileSys.rename {old=File.platform_path (path ".tmp"), new=File.platform_path (path ".tsv")};
                writeln ("TV_DONE " ^ id))
           | Exn.Exn e => if Exn.is_interrupt e then Exn.reraise e
               else (File.write (path ".error") (Runtime.exn_message e ^ "\n"); writeln ("TV_ERROR " ^ id))
        end
    | _ => error "Expected id, crate path, entries path"
in List.app process (File.read_lines (Path.explode (getenv "TV_JOBS"))) end
\<close>
end
