theory RL_Env
  imports RL_Surface
begin

type_synonym 'a path_table = "(path_id \<times> 'a) list"

text \<open>Evidence from the signature is scoped to definition checking.
  A program environment built for evaluation has no assumed bounds.\<close>
datatype given_bound = GivenClone ty | GivenCopy ty | GivenTrait path_id ty

record genv =
  given_bounds :: "given_bound list"
  symbols :: symtab
  bigint_module :: "path_id option"
  adt_table :: "item path_table"
  ctor_table :: "(path_id \<times> fields) path_table"
  fn_table :: "fn_decl path_table"
  fn_modules :: "path_id path_table"
  block_functions :: "(path_id \<times> (sym_id \<times> fn_decl) list) list"
  const_table :: "(ty \<times> expr) path_table"
  alias_table :: "ty path_table"
  use_table :: "path_id path_table"
  glob_imports :: "(path_id \<times> path_id) list"
  impl_table :: "(path_id \<times> item) list"
  trait_table :: "item path_table"
  alias_params :: "gparam list path_table"
  late_types :: bool
  bodies_elaborated :: bool
  module_paths :: "path_id list"
  loaded_modules :: "path_id list"

fun function_name :: "fn_decl \<Rightarrow> sym_id" where
  "function_name (FnDecl _ _ (FnSig n _ _ _ _) _) = n"

primrec flatten_item :: "item \<Rightarrow> path_id \<Rightarrow> (path_id \<times> item) list" where
  "flatten_item (IMod v n body) m = (m, IMod v n None) # concat (map (\<lambda>f. f (m @ [n]))
     (case_option [] id (map_option (map flatten_item) body)))"
| "flatten_item (IFn f) m = [(m, IFn f)]"
| "flatten_item (IConst v n t e) m = [(m, IConst v n t e)]"
| "flatten_item (IEnum a v n g w vs) m = [(m, IEnum a v n g w vs)]"
| "flatten_item (IStruct a v n g w fs) m = [(m, IStruct a v n g w fs)]"
| "flatten_item (IMacro mac) m = [(m, IMacro mac)]"
| "flatten_item (IUse v u) m = [(m, IUse v u)]"
| "flatten_item (IAlias v n g w t) m = [(m, IAlias v n g w t)]"
| "flatten_item (IImpl a g tr t w fs) m = [(m, IImpl a g tr t w fs)]"
| "flatten_item (ITrait a v tr g b w fs) m = [(m, ITrait a v tr g b w fs)]"
| "flatten_item (IAttributed _ i) m = flatten_item i m"
| "flatten_item (IModuleLints _ xs) m = concat (map (\<lambda>f. f m) (map flatten_item xs))"

primrec import_entries :: "use_tree \<Rightarrow> path_id \<Rightarrow> (sym_id option \<times> path_id) list" where
  "import_entries (UName n) p = [(Some n, p @ [n])]"
| "import_entries (URename n alias) p = [(Some alias, p @ [n])]"
| "import_entries UGlob p = [(None, p)]"
| "import_entries (UPath n u) p = import_entries u (p @ [n])"
| "import_entries (UGroup us) p = concat (map (\<lambda>f. f p) (map import_entries us))"

fun register_item :: "(path_id \<times> item) \<Rightarrow> genv \<Rightarrow> genv" where
  "register_item (m, IFn f) ge = ge\<lparr>fn_table := (m @ [function_name f],f) # fn_table ge\<rparr>"
| "register_item (m, IConst v n t e) ge =
     ge\<lparr>const_table := (m @ [n],t,e) # const_table ge\<rparr>"
| "register_item (m, IAlias v n gs ws t) ge = ge\<lparr>alias_table := (m @ [n],t) # alias_table ge, alias_params := (m @ [n],gs) # alias_params ge\<rparr>"
| "register_item (m, IStruct a v n g w fs) ge = (let p = m @ [n] in
     ge\<lparr>adt_table := (p, IStruct a v n g w fs) # adt_table ge,
        ctor_table := (p,p,fs) # ctor_table ge\<rparr>)"
| "register_item (m, IEnum a v n g w vs) ge = (let p = m @ [n] in
     ge\<lparr>adt_table := (p, IEnum a v n g w vs) # adt_table ge,
        ctor_table := map (\<lambda>(k,fs). (p @ [k],p,fs)) vs @ ctor_table ge\<rparr>)"
| "register_item (m, IUse v u) ge = (let
     es = import_entries u []
   in ge\<lparr>use_table := [(m @ [n], p). (Some n,p) \<leftarrow> es] @ use_table ge,
        glob_imports := [(m,p). (None,p) \<leftarrow> es] @ glob_imports ge\<rparr>)"
| "register_item (m, IMod _ n _) ge = ge\<lparr>module_paths := (m @ [n]) # module_paths ge\<rparr>"
| "register_item _ ge = ge"

fun module_items :: "module \<Rightarrow> (path_id \<times> item) list" where
  "module_items (Module m xs) = concat (map (\<lambda>i. flatten_item i m) xs)"

primrec inline_module_paths :: "item \<Rightarrow> path_id \<Rightarrow> path_id list" where
  "inline_module_paths (IMod _ n body) m =
     (let path = m @ [n] in case_option [] (\<lambda>children. path # concat (map (\<lambda>f. f path) children))
        (map_option (map inline_module_paths) body))"
| "inline_module_paths (IAttributed _ item) m = inline_module_paths item m"
| "inline_module_paths (IModuleLints _ xs) m = concat (map (\<lambda>f. f m) (map inline_module_paths xs))"
| "inline_module_paths (IFn _) m = []"
| "inline_module_paths (IStruct _ _ _ _ _ _) m = []"
| "inline_module_paths (IEnum _ _ _ _ _ _) m = []"
| "inline_module_paths (ITrait _ _ _ _ _ _ _) m = []"
| "inline_module_paths (IImpl _ _ _ _ _ _) m = []"
| "inline_module_paths (IAlias _ _ _ _ _) m = []"
| "inline_module_paths (IConst _ _ _ _) m = []"
| "inline_module_paths (IMacro _) m = []"
| "inline_module_paths (IUse _ _) m = []"

text \<open>A path qualifier fixes the starting module. Imports without a
  qualifier are relative to the module where the use item is declared.\<close>

fun qualified_candidate :: "symtab \<Rightarrow> path_id \<Rightarrow> path_id \<Rightarrow> path_id option" where
  "qualified_candidate tab m [] = Some m"
| "qualified_candidate tab m (n # ns) = (case path_names tab [n] of
      [''crate''] \<Rightarrow> Some ns
    | [''''] \<Rightarrow> None
    | [''self''] \<Rightarrow> Some (m @ ns)
    | [''super''] \<Rightarrow> (if m = [] then None else qualified_candidate tab (butlast m) ns)
    | _ \<Rightarrow> Some (m @ (n # ns)))"

definition qualified_start :: "symtab \<Rightarrow> sym_id \<Rightarrow> bool" where
  "qualified_start tab n = (path_names tab [n] \<in> {[''crate''],[''''],[''self''],[''super'']})"

definition hits_at :: "'a path_table \<Rightarrow> path_id list \<Rightarrow> path_id list" where
  "hits_at table qs = remdups (filter (\<lambda>q. map_of table q \<noteq> None) qs)"

fun lookup_path_hits :: "genv \<Rightarrow> 'a path_table \<Rightarrow> path_id \<Rightarrow> path_id \<Rightarrow> path_id list" where
  "lookup_path_hits ge table m [] = []"
| "lookup_path_hits ge table m (n # ns) = (let tab = symbols ge; p = n # ns; key = m @ [n];
      rooted = qualified_candidate tab m;
      aliases = map snd (filter (\<lambda>q. fst q = key) (use_table ge));
      direct = hits_at table ((m @ p) # map (\<lambda>q. q @ ns) (List.map_filter rooted aliases));
      local_prefix = ns \<noteq> [] \<and>
        (key \<in> set (module_paths ge) \<or> map_of (adt_table ge) key \<noteq> None \<or> map_of (alias_table ge) key \<noteq> None)
    in if qualified_start tab n then hits_at table (option_list (rooted p))
       else if direct \<noteq> [] \<or> local_prefix then direct
       else hits_at table (map (\<lambda>q. q @ p)
         (List.map_filter rooted [q. (k,q) \<leftarrow> glob_imports ge, k = m])))"

definition type_namespace :: "genv \<Rightarrow> unit path_table" where
  "type_namespace ge = map (\<lambda>p. (p,())) (map fst (adt_table ge) @ map fst (alias_table ge))"

fun adt_owner :: "nat \<Rightarrow> genv \<Rightarrow> path_id \<Rightarrow> path_id \<Rightarrow> path_id option" where
  "adt_owner fuel ge m p = (case fuel of 0 \<Rightarrow> None | Suc k \<Rightarrow>
     (case lookup_path_hits ge (type_namespace ge) m p of [q] \<Rightarrow>
       (case map_of (adt_table ge) q of Some _ \<Rightarrow> Some q | None \<Rightarrow> do {
          t \<leftarrow> map_of (alias_table ge) q;
          case t of TyAdt r [] \<Rightarrow> adt_owner k ge (butlast q) (written_path r) | _ \<Rightarrow> None })
      | _ \<Rightarrow> None))"

definition lookup_path :: "genv \<Rightarrow> 'a path_table \<Rightarrow> path_id \<Rightarrow> path_id \<Rightarrow> path_id option" where
  "lookup_path ge table m p = (case lookup_path_hits ge table m p of
       [q] \<Rightarrow> Some q
     | [] \<Rightarrow> (if length p < 2 then None else do {
         owner \<leftarrow> adt_owner (Suc (length (alias_table ge))) ge m (butlast p);
         let q = owner @ [last p]; if map_of table q = None then None else Some q })
     | _ \<Rightarrow> None)"

definition no_local_type_name :: "genv \<Rightarrow> path_id \<Rightarrow> sym_id \<Rightarrow> bool" where
  "no_local_type_name ge m n =
     (let p = m @ [n] in p \<notin> set (module_paths ge) \<and> map_of (adt_table ge) p = None \<and>
       map_of (alias_table ge) p = None)"

definition external_crate_is_visible :: "genv \<Rightarrow> path_id \<Rightarrow> string \<Rightarrow> bool" where
  "external_crate_is_visible ge m name =
     (\<not> list_ex (\<lambda>(p,_). p = m) (glob_imports ge) \<and>
      (case symbol (symbols ge) name of None \<Rightarrow> True
       | Some n \<Rightarrow> no_local_type_name ge m n \<and> map_of (use_table ge) (m @ [n]) = None))"

definition std_is_external :: "genv \<Rightarrow> path_id \<Rightarrow> bool" where
  "std_is_external ge m = external_crate_is_visible ge m ''std''"

definition standard_path :: "genv \<Rightarrow> path_id \<Rightarrow> path_id \<Rightarrow> string list \<Rightarrow> bool \<Rightarrow> bool" where
  "standard_path ge m p names prelude = (let
     spell = path_names (symbols ge);
     standard = (\<lambda>q. spell q = [] # names \<or> (spell q = names \<and> std_is_external ge m))
   in standard p \<or> (case p of [n] \<Rightarrow> spell p = [last names] \<and> no_local_type_name ge m n \<and>
         \<not> list_ex (\<lambda>(q,_). q = m) (glob_imports ge) \<and>
         (case map_of (use_table ge) (m @ [n]) of Some q \<Rightarrow> standard q | None \<Rightarrow> prelude)
       | _ \<Rightarrow> False))"

text \<open>The evaluator supports the prelude panic macro and direct imports
  from the standard crates. An unresolved glob import can supply that name.\<close>
definition standard_panic_macro :: "genv \<Rightarrow> path_id \<Rightarrow> bool" where
  "standard_panic_macro ge m = (let
     imports = (case symbol (symbols ge) ''panic'' of None \<Rightarrow> []
       | Some n \<Rightarrow> map snd (filter (\<lambda>(p,_). p = m @ [n]) (use_table ge)));
     standard = (\<lambda>p. let names = path_names (symbols ge) p in
       list_ex (\<lambda>root. names = [[],root,''panic''] \<or>
          (names = [root,''panic''] \<and> external_crate_is_visible ge m root)) [''std'',''core''])
   in if imports = [] then \<not> list_ex (\<lambda>(p,_). p = m) (glob_imports ge)
      else list_all standard imports)"

fun standard_container :: "genv \<Rightarrow> path_id \<Rightarrow> path_id \<Rightarrow> container_kind \<Rightarrow> bool" where
  "standard_container ge m p CBox = standard_path ge m p [''std'', ''boxed'', ''Box''] True"
| "standard_container ge m p CRc = standard_path ge m p [''std'', ''rc'', ''Rc''] False"
| "standard_container ge m p CPhantom = standard_path ge m p [''std'', ''marker'', ''PhantomData''] False"

definition standard_new :: "genv \<Rightarrow> path_id \<Rightarrow> path_id option \<Rightarrow> container_kind \<Rightarrow> bool" where
  "standard_new ge m p k = (case p of None \<Rightarrow> True | Some q \<Rightarrow>
     q \<noteq> [] \<and> path_names (symbols ge) [last q] = [''new''] \<and> standard_container ge m (butlast q) k)"

fun register_impl :: "(path_id \<times> item) \<Rightarrow> genv \<Rightarrow> genv" where
  "register_impl (m, IImpl a [] None (TyAdt p []) [] fs) ge = (
     if \<not> list_all is_method fs then ge\<lparr>impl_table := (m,IImpl a [] None (TyAdt p []) [] fs) # impl_table ge\<rparr>
     else case adt_owner (Suc (length (alias_table ge))) ge m (written_path p) of
     None \<Rightarrow> ge | Some owner \<Rightarrow> (let entries = map (\<lambda>f. (owner @ [function_name f],f)) (impl_functions fs) in
       ge\<lparr>fn_table := entries @ fn_table ge, fn_modules := map (\<lambda>(q,f). (q,m)) entries @ fn_modules ge\<rparr>))"
| "register_impl (m, ITrait a v tr gs bs ws fs) ge =
    ge\<lparr>trait_table := (m @ tr,ITrait a v tr gs bs ws fs) # trait_table ge\<rparr>"
| "register_impl (m, IImpl a gs (Some tr) t ws fs) ge =
    ge\<lparr>impl_table := (m,IImpl a gs (Some tr) t ws fs) # impl_table ge\<rparr>"
| "register_impl _ ge = ge"

text \<open>Use an unspellable path outside the source symbol table for the
  prelude Option used by checked division. Actual constructors are resolved
  after local declarations and imports. This table is not a source module.\<close>

definition checked_option :: "symtab \<Rightarrow> (path_id \<times> sym_id \<times> sym_id) option" where
  "checked_option tab = do {
    _ \<leftarrow> symbol tab ''checked_div'';
    none \<leftarrow> symbol tab ''None'';
    some \<leftarrow> symbol tab ''Some'';
    marker \<leftarrow> (case tab of SymTab ns \<Rightarrow> checked_index (Suc (length ns)));
    Some ([marker,none],none,some) }"

definition register_checked_option :: "genv \<Rightarrow> genv" where
  "register_checked_option ge = (case checked_option (symbols ge) of None \<Rightarrow> ge
   | Some (p,none,some) \<Rightarrow> register_item (butlast p,
       IEnum [] Pub (last p) [GPType none []] []
         [(none,FUnit),(some,FTuple [(Pub,TyVar none)])]) ge)"

definition pattern_env :: "genv \<Rightarrow> path_id \<Rightarrow> genv" where
  "pattern_env ge p = (case symbols ge of SymTab ns \<Rightarrow>
     if length p = 3 \<and> Some (hd p) = checked_index (Suc (length ns))
     then register_checked_option ge else ge)"

section \<open>A closed external interface for the wrapped number library\<close>

text \<open>Check the declarations, macro token trees and invocations, including
  the two external trait implementations, in the crate's own symbol table.
  Ordinary functions are deliberately absent from the contract. Their bodies
  and both explicit impl bodies go through the instance checker.\<close>

external_file "contracts/wrapped.rs"
local_setup \<open>fn lthy =>
  let
    val dir = Resources.master_directory (Proof_Context.theory_of lthy)
    val src = File.read (Path.append dir (Path.explode "contracts/wrapped.rs"))
  in Local_Theory.define ((Binding.name "wrapper_contract", NoSyn),
       ((Binding.name "wrapper_contract_def", []), HOLogic.mk_literal src)) lthy |> snd end\<close>

declare wrapper_contract_def[code]

definition wrapper_scope :: "symtab \<Rightarrow> (path_id \<times> item) list \<Rightarrow> path_id option" where
  "wrapper_scope tab items = do {
     n \<leftarrow> symbol tab ''Rust_Source_BigInt'';
     let ms = [i. (p,i) \<leftarrow> items, p = [n], (case i of IFn _ \<Rightarrow> False | _ \<Rightarrow> True)];
     if ms = [] then None else do {
       (_,md) \<leftarrow> parse_text tab (String.explode wrapper_contract);
       if ms = map snd (module_items md) then Some [n] else None } }"

definition wrapped_name :: "genv \<Rightarrow> ty \<Rightarrow> string option" where
  "wrapped_name ge t = (case t of
      TyBigInt \<Rightarrow> (if bigint_module ge = None then None else Some ''BigInt'')
    | TyAdt (PathRef _ (Some p)) [] \<Rightarrow>
        (if p \<noteq> [] \<and> bigint_module ge = Some (butlast p) then
          (let s = name_text (symbols ge) (last p) in
             if s \<in> {''Nat'',''Integer'',''Int''} then Some s else None)
         else None)
    | _ \<Rightarrow> None)"

definition wrapper_ty :: "genv \<Rightarrow> string \<Rightarrow> ty option" where
  "wrapper_ty ge s = do {
     m \<leftarrow> bigint_module ge; n \<leftarrow> symbol (symbols ge) s;
     let p = m @ [n]; let t = TyAdt (PathRef p (Some p)) [];
     if wrapped_name ge t = Some s \<and> map_of (adt_table ge) p \<noteq> None then Some t else None }"

definition associated_number :: "genv \<Rightarrow> path_id \<Rightarrow> path_id \<Rightarrow> ty option" where
  "associated_number ge m p = (if bigint_module ge = None \<or> p = [] then None
    else if bigint_module ge = Some m \<and> path_names (symbols ge) p = [''BigInt''] then Some TyBigInt
    else do {
       q \<leftarrow> lookup_path ge (type_namespace ge) m p;
       let t = TyAdt (PathRef q (Some q)) [];
       if wrapped_name ge t \<noteq> None then Some t else None })"

definition num_external :: "genv \<Rightarrow> path_id \<Rightarrow> path_id \<Rightarrow> string list \<Rightarrow> bool" where
  "num_external ge m p names = (bigint_module ge \<noteq> None \<and>
     path_names (symbols ge) p = ''num_bigint'' # names \<and>
     external_crate_is_visible ge m ''num_bigint'')"

definition number_factory :: "genv \<Rightarrow> path_id \<Rightarrow> path_id \<Rightarrow> bool" where
  "number_factory ge m p = (bigint_module ge \<noteq> None \<and> p \<noteq> [] \<and>
     ((name_text (symbols ge) (last p) = ''from_bigint'' \<and>
         associated_number ge m (butlast p) \<noteq> None) \<or>
       num_external ge m p [''BigInt'',''from_bytes_be'']))"

definition number_constant :: "genv \<Rightarrow> path_id \<Rightarrow> path_id \<Rightarrow> bool" where
  "number_constant ge m p = (bigint_module ge \<noteq> None \<and> p \<noteq> [] \<and>
     ((name_text (symbols ge) (last p) = ''ZERO'' \<and>
       (associated_number ge m (butlast p) \<noteq> None \<or>
         (bigint_module ge = Some m \<and> path_names (symbols ge) (butlast p) = [''Self'']))) \<or>
       list_ex (\<lambda>s. num_external ge m p [''Sign'',s]) [''Plus'',''Minus'',''NoSign'']))"

fun build_genv :: "crate \<Rightarrow> genv" where
  "build_genv (Crate tab ms) = (let items = concat (map module_items ms);
       loaded = concat (map (\<lambda>md. case md of Module m xs \<Rightarrow>
         m # concat (map (\<lambda>i. inline_module_paths i m) xs)) ms)
     in foldr register_impl items (foldr register_item items
     \<lparr>given_bounds = [], symbols = tab, bigint_module = wrapper_scope tab items, adt_table = [], ctor_table = [], fn_table = [], fn_modules = [], block_functions = [], const_table = [],
      alias_table = [], use_table = [], glob_imports = [], impl_table = [], trait_table = [], alias_params = [], late_types = False, bodies_elaborated = False,
      module_paths = map (\<lambda>md. case md of Module p _ \<Rightarrow> p) ms, loaded_modules = loaded\<rparr>))"

text \<open>Use this constructor only for the output of whole-crate elaboration
  or for explicitly supplied, already linked monomorphic declarations.
  The parser always uses build_genv. Raw declarations require instance checking.\<close>
definition linked_genv :: "crate \<Rightarrow> genv" where
  "linked_genv c = (build_genv c)\<lparr>bodies_elaborated := True\<rparr>"

fun fn_module :: "genv \<Rightarrow> path_id \<Rightarrow> path_id" where
  "fn_module ge p = case_option (butlast p) id (map_of (fn_modules ge) p)"

text \<open>Block items are visible from the start of a block and cannot capture
  variables. A block function address contains its lexical depth and symbol.
  Its first component is outside the crate symbol table. Calling it restores
  its defining scope, including mutually recursive siblings.\<close>

fun block_marker :: "symtab \<Rightarrow> sym_id option" where
  "block_marker (SymTab names) = checked_index (length names)"

fun enter_block :: "genv \<Rightarrow> path_id \<Rightarrow> blk \<Rightarrow> genv" where
  "enter_block ge m (Body ss tail) = (let fs = [(function_name f,f). SLocalFn f \<leftarrow> ss] in
    if fs = [] then ge else ge\<lparr>block_functions := (m,fs) # block_functions ge\<rparr>)"

definition local_fn_path :: "genv \<Rightarrow> sym_id \<Rightarrow> path_id option" where
  "local_fn_path ge n = do { mark \<leftarrow> block_marker (symbols ge);
     i \<leftarrow> List.find (\<lambda>i. map_of (snd (block_functions ge ! i)) n \<noteq> None) [0..<length (block_functions ge)];
     d \<leftarrow> checked_index i; Some [mark,d,n] }"

fun is_block_path :: "genv \<Rightarrow> path_id \<Rightarrow> bool" where
  "is_block_path ge [mark,d,n] = (Some mark = block_marker (symbols ge))"
| "is_block_path ge _ = False"

definition function_context :: "genv \<Rightarrow> path_id \<Rightarrow> (genv \<times> path_id \<times> fn_decl) option" where
  "function_context ge p = (if is_block_path ge p then
      (case drop (index_value (p ! 1)) (block_functions ge) of [] \<Rightarrow> None | (m,fs) # rest \<Rightarrow>
         map_option (\<lambda>f. (ge\<lparr>block_functions := (m,fs) # rest\<rparr>,m,f)) (map_of fs (last p)))
     else map_option (\<lambda>f. (ge\<lparr>block_functions := []\<rparr>,fn_module ge p,f)) (map_of (fn_table ge) p))"

text \<open>Only the non-generic inherent implementations registered above
  have entries in fn_modules. A trait method gets Self from dispatch instead.\<close>
definition inherent_self :: "genv \<Rightarrow> path_id \<Rightarrow> ty option" where
  "inherent_self ge p = (if map_of (fn_modules ge) p = None then None else
      Some (TyAdt (PathRef (butlast p) (Some (butlast p))) []))"

definition standard_value :: "genv \<Rightarrow> path_id \<Rightarrow> (sym_id \<times> ast_index) list \<Rightarrow> path_id \<Rightarrow> string list \<Rightarrow> bool" where
  "standard_value ge m env p names = (standard_path ge m p names False \<and>
    (case p of [n] \<Rightarrow> map_of env n = None \<and> local_fn_path ge n = None \<and>
      map_of (fn_table ge) (m@[n]) = None \<and> map_of (const_table ge) (m@[n]) = None
    | _ \<Rightarrow> True))"

text \<open>Select the monomorphic verification input before elaboration. The full crate
  remains available to the frontend. Subsequent lookup is restricted to selected
  declarations, so an excluded polymorphic dependency cannot be called.\<close>

fun mono_module :: "module \<Rightarrow> module" where
  "mono_module (Module m xs) = Module m (filter wf_mono_item xs)"

fun mono_items :: "crate \<Rightarrow> crate" where
  "mono_items (Crate tab ms) = Crate tab (map mono_module ms)"

end
