theory Inspect
  imports RustLight_Semantics.RL_Validation
begin

text \<open>Try bool first. If it fails a declared bound, try uniform
  instantiations by closed ADTs, then by the receiver types of impls
  instantiated with these types. A body failure at an admissible
  instance is final and never triggers selection of another witness.\<close>
definition actuals where
  "actuals gs t = replicate (length (formal_ids gs)) t"

definition candidates where
  "candidates ge = TyBool # [TyAdt (PathRef p (Some p)) []. (p,i) \<leftarrow> adt_table ge, adt_formals i = []]"

fun receivers where
  "receivers ge (m,IImpl _ gs _ head _ _) = List.map_filter
     (\<lambda>t. type_at ge m (zip (formal_ids gs) (actuals gs t)) None head) (candidates ge)"
| "receivers ge _ = []"

definition witness where
  "witness ge admiss = (case List.find admiss (candidates ge) of Some t \<Rightarrow> Some t
    | None \<Rightarrow> List.find admiss (remdups (concat (map (receivers ge) (impl_table ge)))))"

type_synonym inspection = "String.literal \<times> String.literal"

fun inspect_function :: "genv \<Rightarrow> (path_id \<times> fn_decl) \<Rightarrow> inspection" where
  "inspect_function ge (p,FnDecl a v (FnSig n gs args rt ws) body) = (let
     m = fn_module ge p; sig = FnSig n gs args rt ws; tab = symbols ge;
     admiss = (\<lambda>t. allowed_signature ge m (zip (formal_ids gs) (actuals gs t)) (inherent_self ge p) sig)
    in (String.implode (path_text tab p),
       if check_definition ge m [] [] (inherent_self ge p) (FnDecl a v sig body) = None then STR ''definition''
       else case witness ge admiss of None \<Rightarrow> STR ''no witness''
        | Some t \<Rightarrow> if prepare_instance ge p (actuals gs t) = None then STR ''body''
          else String.implode (if formal_ids gs = [] then ''closed'' else type_text tab t)))"

fun inspect_impl :: "genv \<Rightarrow> (path_id \<times> item) \<Rightarrow> inspection list" where
  "inspect_impl ge (m,IImpl _ gs (Some (TyAdt p [])) head ws fs) = (let path = written_path p; tab = symbols ge;
     receiver = (\<lambda>t. type_at ge m (zip (formal_ids gs) (actuals gs t)) None head)
   in (String.implode (''%'' @ path_text tab m @ ''/'' @ type_text tab head @ ''/'' @ path_text tab path),
        case lookup_path ge (trait_table ge) m path of None \<Rightarrow> STR ''trait'' | Some tr \<Rightarrow>
          if valid_impl_head ge m gs ws tr head then STR ''impl'' else STR ''head'')
      # map (\<lambda>f. case f of FnDecl a v (FnSig n ds args rt ps) b \<Rightarrow>
     (String.implode (''@'' @ path_text tab m @ ''/'' @ type_text tab head @ ''/'' @ path_text tab (path@[n])),
      case lookup_path ge (trait_table ge) m path of None \<Rightarrow> STR ''trait'' | Some tr \<Rightarrow>
      if check_method_definition ge m gs ws tr head f = None then STR ''definition'' else
      (case witness ge (\<lambda>t. case receiver t of None \<Rightarrow> False | Some u \<Rightarrow>
                  admissible ge (Some [(tr,u)])) of None \<Rightarrow> STR ''no witness''
       | Some t \<Rightarrow> (case receiver t of None \<Rightarrow> STR ''receiver'' | Some u \<Rightarrow>
          (case method_instance ge tr u n (actuals ds t) of None \<Rightarrow> STR ''method''
           | Some (q,theta,d) \<Rightarrow> if check_method_instance ge tr u q theta d = None then STR ''body''
              else String.implode (if formal_ids gs @ formal_ids ds = [] then ''closed'' else type_text tab t)))))) (impl_functions fs))"
| "inspect_impl ge _ = []"

definition inspect :: "(integer list list \<times> integer list) list \<Rightarrow> inspection list" where
  "inspect ss = (let files = map (map_prod (map import_octets) import_octets) ss;
     inputs = map (map_prod (map import_octets) import_octets) (library_files ss) in
     case parse_crate inputs of None \<Rightarrow> [(STR ''#'',STR ''parse'')]
       | Some (Crate tab ms) \<Rightarrow> (let ge = build_genv (Crate tab ms) in
          map (\<lambda>(m,file). case m of Module p items \<Rightarrow>
            (String.implode (''#'' @ path_text tab p),
             if disabled_test_module (snd file) then STR ''cfg(test)''
             else if parse_module tab (print_module tab m) = Some (tab,Module [] items)
             then STR ''roundtrip'' else STR ''printing'')) (zip ms files)
          @ map (inspect_function ge) (fn_table ge) @ concat (map (inspect_impl ge) (impl_table ge))))"

ML \<open>
local
  val run = @{code inspect}
  val output = Path.explode "inspect.tsv"
  val _ = File.write output ""
  fun inspect_dir dir =
    let
      val files = Rustlight_Import.inputs (Path.explode dir)
        |> map (fn (ps,f) => (map Rustlight_Import.octets ps, Rustlight_Import.octets (File.read f)))
      fun row (name,status) = space_implode "\t" [dir,name,status] ^ "\n"
      val _ = writeln dir
    in File.append output (implode (map row (run files))) end
in val _ = List.app inspect_dir (File.read_lines (Path.explode "all")) end
\<close>
end
