(* Run on the Rust heap. Keep the source theory unchanged. Isabelle's command
   spans and actual Generated_Files determine which package belongs to a call. *)
local
  val root = Path.explode (getenv "TV_OUT")
  val source = getenv "TV_THEORY"
  val results = Thy_Info.use_theories (Options.default ()) "Rust" [(source, Position.none)]
  fun source_path thy = Path.append (Resources.master_directory thy)
    (Resources.thy_path (Path.basic (Context.theory_base_name thy))) |> File.platform_path
  fun field s =
    if exists (fn a => String.isSubstring a s) ["\n", "\r", "\t"]
    then error "Control character in export metadata" else s
  fun record name cols =
    File.append (Path.append root (Path.basic name)) (space_implode "\t" (map field cols) ^ "\n")
  (* Batch processes have no Scala callback for Isabelle_System.make_directory. *)
  fun mkdir p = if File.is_dir p then ()
    else (mkdir (Path.dir p); OS.FileSys.mkDir (File.platform_path p))
  fun write ({path, content, ...}: Generated_Files.file) =
    let val output = Path.append root path
    in mkdir (Path.dir output); Bytes.write output content end
  fun dependency (thy, segments) =
    let
      val load = Keyword.is_theory_load (Thy_Header.get_keywords thy)
      val extra = exists (fn ({command, ...}: Document_Output.segment) =>
        load (Toplevel.name_of command)) segments
    in record "dependencies.tsv" [source_path thy, Bool.toString extra] end

  (* Same arguments as export_code. Checking commands do not export packages. *)
  val kw = Parse.$$$
  val target = kw "in" |-- Parse.name -- Scan.optional (kw "module_name" |-- Parse.name) ""
    --| Scan.option ((kw "file_prefix" || kw "file") |-- Parse.path_input)
    --| Scan.option (kw "(" |-- Parse.args --| kw ")")
  val spec = Scan.option (kw "open") |-- Scan.repeat1 Parse.term --
    ((kw "checking" |-- Scan.repeat (Scan.one (K true)) >> K []) || Scan.repeat target)
  fun collect (i, {span, command, state, ...}: Document_Output.segment) old =
    if Toplevel.is_toplevel state then old
    else
      let
        val thy = Toplevel.theory_of state
        val files = Generated_Files.get_files thy
      in
        if Toplevel.name_of command <> "export_code" then files
        else
          let
            val tokens = tl (filter Token.is_proper (Command_Span.content span))
            val (raw, targets) = case Scan.read Token.stopper spec tokens of
                SOME args => args | NONE => error "Unsupported export_code syntax"
            val rust = filter (fn (lang, _) => lang = "Rust") targets
            val fresh = filter_out (fn f => exists (fn g => #path f = #path g) old) files
            val crates = fresh |> map #path |> filter (fn p => Path.implode (Path.base p) = "Cargo.toml")
            val line = the_default 0 (Position.line_of (Toplevel.pos_of command))
            val ctxt = Toplevel.context_of state
            fun entry prefix modname c =
              let
                val T = Sign.the_const_type thy c
                val encoded = YXML.string_of_body (Term_XML.Encode.typ T)
                val generic = not (null (Term.add_tfreesT T []) andalso null (Term.add_tvarsT T []))
              in record "entries.tsv" [string_of_int i, string_of_int line, prefix, modname,
                   c, SHA1.rep (SHA1.digest encoded), Bool.toString generic] end
            fun package modname manifest =
              let
                val prefix = Path.implode (Path.dir manifest)
                fun explicit term =
                  (case Syntax.parse_input ctxt (K NONE) (K Markup.empty)
                      (SOME o Symbol_Pos.implode o #1) term of
                     SOME s => s <> "_" andalso not (String.isSuffix "._" s)
                   | NONE => true)
                val _ = if forall explicit raw then ()
                  else error "Wildcard export requires named selection"
                val names = Code_Thingol.read_const_exprs ctxt raw
                val _ = if null names then error "No HOL constants in Rust export" else ()
                val _ = List.app (entry prefix modname) names
                val _ = fresh |> filter (String.isPrefix (prefix ^ "/") o Path.implode o #path)
                  |> List.app write
              in () end
            val _ = case (rust, crates) of
                ([], _) => ()
              | ([(_, modname)], [manifest]) => package modname manifest
              | _ => error "Expected one logical Cargo package for this Rust export command"
          in files end
      end
  val _ = List.app dependency results
  val (input, segments) = the_single (filter (fn (thy, _) =>
    Context.theory_base_name thy = Path.implode (Path.base (Path.explode source))) results)
in
  val _ = Theory.ancestors_of input |> map Context.theory_long_name
    |> filter (String.isPrefix "Rust.") |> sort_strings
    |> List.app (fn name => record "imports.tsv" [name])
  val _ = fold collect (map_index I segments) []
end;
