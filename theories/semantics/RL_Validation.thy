theory RL_Validation
  imports RL_Diff_Export
begin

text \<open>The observation is made after the ordinary RustLight call boundary.
  No host-language implementation of a tested function is linked to the model.
  Only nullary, scalar-result wrappers are used for the differential tests.\<close>

definition observe_call :: "nat \<Rightarrow> genv \<Rightarrow> integer list \<Rightarrow> integer \<times> integer \<times> bool" where
  "observe_call k ge name = (case lookup_symbol (symbols ge) (import_octets name) of
    None \<Rightarrow> (17,0,False)
  | Some n \<Rightarrow> (case prepare_instance ge [n] [] of None \<Rightarrow> (18,0,False)
    | Some (scope,m,theta,body) \<Rightarrow> (let
         (out,s) = execute (eval_call_with_types (Suc k) ge [n] [] []) empty_memory;
         (tag,v) = observe out;
         clean = (list_all ((=) StackDead) (stack_slots s) \<and> list_all ((=) HeapDead) (heap_cells s))
       in (tag,v,clean))))"

text \<open>Check all declarations once, independently of the requested
  calls. A definition failure is a checking error even if a particular
  invocation would happen to type-check. The evaluator still checks
  concrete instances and selects implementations as calls are reached.\<close>
definition validate_batch ::
  "integer \<Rightarrow> (integer list list \<times> integer list) list \<Rightarrow> integer list list \<Rightarrow> (integer \<times> integer \<times> bool) list option" where
  "validate_batch k files names = do {
     c \<leftarrow> parse_crate (map (map_prod (map import_octets) import_octets) files);
     let ge = build_genv c;
     if check_definitions ge then Some (map (observe_call (nat_of_integer k) ge) names)
     else Some (map (\<lambda>_. (18,0,False)) names) }"

text \<open>These exports sometimes include a hand-written test module.
  Library validation is opt-in. Preserve its file name and module path,
  disabling only an entire file of the form #[cfg(test)] mod name { ... }.
  The strict parser, rust_import and validate_batch do not discard tokens.\<close>
definition disabled_test_module :: "byte list \<Rightarrow> bool" where
  "disabled_test_module bs = (case lex_source bs of
      Some [hash, Group Square [cfg, Group Round [test]], md, Atom NameTok n, Group Curly body] \<Rightarrow>
        hash = ty_sym ''#'' \<and> cfg = token_name ''cfg'' \<and> test = token_name ''test'' \<and>
        md = token_name ''mod'' \<and> decl_name n
    | _ \<Rightarrow> False)"

definition library_files where
  "library_files files = map (\<lambda>(p,bs). (p, if disabled_test_module (import_octets bs) then [] else bs)) files"

definition validate_library_batch where
  "validate_library_batch k files names = validate_batch k (library_files files) names"

text \<open>Closed, nullary, scalar observers have no incoming roots. On
  unwind, drop remaining initialized locals in reverse slot order. This
  boundary is explicit: ordinary calls and diagnostic executions retain
  their original observation point. No heap sweep or forced zero counts.\<close>
definition unwind_boundary :: "'a action \<Rightarrow> 'a action" where
  "unwind_boundary a = Action (\<lambda>s. case execute a s of
      (ResPanic,t) \<Rightarrow> (ResPanic,cleanup_from (length (stack_slots s)) t)
    | other \<Rightarrow> other)"

text \<open>Use the ordinary RustLight evaluator. The outer catch boundary
  contains a closed call, exactly as in the native test driver. Retain
  the diagnostic flag on panic from the original observer separately.\<close>
definition observe_closed :: "nat \<Rightarrow> genv \<Rightarrow> integer list \<Rightarrow> integer \<times> integer \<times> bool" where
  "observe_closed k ge name = (case lookup_symbol (symbols ge) (import_octets name) of
    None \<Rightarrow> (17,0,False)
  | Some n \<Rightarrow> (case prepare_instance ge [n] [] of None \<Rightarrow> (18,0,False)
    | Some _ \<Rightarrow> (let
         (out,s) = execute (unwind_boundary (eval_call_with_types (Suc k) ge [n] [] [])) empty_memory;
         (tag,v) = observe out;
         clean = (list_all ((=) StackDead) (stack_slots s) \<and> list_all ((=) HeapDead) (heap_cells s))
       in (tag,v,clean))))"

definition validate_closed where
  "validate_closed k files names = do {
     c \<leftarrow> parse_crate (map (map_prod (map import_octets) import_octets) files);
     let ge = build_genv c;
     if check_definitions ge then Some (map (observe_closed (nat_of_integer k) ge) names)
     else Some (map (\<lambda>_. (18,0,False)) names) }"

end
