structure Rustlight_Import =
struct

fun rust_sources directory =
  File.read_dir directory
  |> sort_strings
  |> maps (fn name =>
      let val path = directory + Path.basic name in
        if File.is_dir path then rust_sources path
        else if File.is_file path andalso #2 (Path.split_ext path) = "rs" then [path]
        else []
      end);

fun module_path root root_file file =
  if File.eq (file, root_file) then []
  else
    let
      val prefix = File.standard_path root ^ "/";
      val relative = unsuffix ".rs" (unprefix prefix (File.standard_path file));
      val parts = space_explode "/" relative;
    in if List.last parts = "mod" then take (length parts - 1) parts else parts end;

fun inputs path =
  if File.is_file path andalso #2 (Path.split_ext path) = "rs" then [([], path)]
  else if File.is_dir path then
    let
      val src = path + Path.basic "src";
      val root = if File.is_dir src then src else path;
      val lib = root + Path.basic "lib.rs";
      val main = root + Path.basic "main.rs";
      val root_file = if File.is_file lib then lib else main;
      val files = rust_sources root;
      val _ = if null files then error ("No Rust sources under " ^ Path.print root) else ();
      val modules = map (fn file => (module_path root root_file file, file)) files;
      val _ = if has_duplicates (eq_fst (op =)) modules
        then error ("Duplicate Rust module paths under " ^ Path.print root) else ();
    in modules end
  else error ("Expected a .rs file or a Rust source directory: " ^ Path.print path);

fun byte_list text =
  HOLogic.mk_list \<^typ>\<open>byte\<close>
    (map (fn c => \<^const>\<open>byte_of_char\<close> $ HOLogic.mk_char (Char.ord c)) (String.explode text));

fun define_crate (binding, input) lthy =
  let
    val master = Resources.master_directory (Proof_Context.theory_of lthy);
    val path = Resources.check_path lthy (SOME master) input
      |> File.full_path master;
    val modules = inputs path;
    fun read_source (name, file) =
      let
        val text = File.read file;
        val term = HOLogic.mk_prod (HOLogic.mk_list \<^typ>\<open>byte list\<close> (map byte_list name),
          byte_list text);
      in (term, (file, SHA1.digest text)) end;
    val (sources, dependencies) = split_list (map read_source modules);
    val parsed = Code_Evaluation.dynamic_value_strict lthy
      (\<^const>\<open>parse_crate\<close> $ HOLogic.mk_list \<^typ>\<open>byte list list \<times> byte list\<close> sources);
    val crate =
      (case parsed of
        Const (\<^const_name>\<open>Some\<close>, _) $ value => value
      | _ => error ("RustLight could not parse " ^ Path.print path));
    val lthy' = Local_Theory.background_theory (fold Resources.provide dependencies) lthy;
    val ((_, (_, equation)), defined) =
      Local_Theory.define ((binding, NoSyn), ((Binding.empty, []), crate)) lthy';
  in
    Code.declare_eqns [(equation, true)] defined
  end;

val _ =
  Outer_Syntax.local_theory \<^command_keyword>\<open>rust_import\<close> "import RustLight source"
    (Parse.binding --| Parse.$$$ "=" -- Parse.path_input >> define_crate);

end;
