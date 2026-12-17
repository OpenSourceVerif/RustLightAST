theory RL_Validation
  imports RL_Execute RL_Diff_Export
begin

text \<open>The observation is made after the ordinary RustLight call boundary.
  No host-language implementation of a tested function is linked to the model.
  Only nullary, scalar-result wrappers are used for the differential tests.\<close>

definition observe_call :: "nat \<Rightarrow> genv \<Rightarrow> integer list \<Rightarrow> integer \<times> integer \<times> bool" where
  "observe_call k ge name = (case lookup_symbol (symbols ge) (import_octets name) of
    None \<Rightarrow> (17,0,False)
  | Some n \<Rightarrow> (case prepare_instance ge [n] [] of None \<Rightarrow> (18,0,False)
    | Some (scope,m,theta,body) \<Rightarrow> (let
         (out,s) = run_action (execute (Suc k) ge [n] [] []) empty_memory;
         (tag,v) = observe out;
         clean = (list_all ((=) Dead) (stack_slots s) \<and> list_all ((=) Dead) (heap_cells s) \<and> rc_extra s = [])
       in (tag,v,clean))))"

definition validate_batch ::
  "integer \<Rightarrow> (integer list list \<times> integer list) list \<Rightarrow> integer list list \<Rightarrow> (integer \<times> integer \<times> bool) list option" where
  "validate_batch k files names = do {
     c \<leftarrow> parse_crate (map (map_prod (map import_octets) import_octets) files);
     let ge = build_genv c;
     Some (map (observe_call (nat_of_integer k) ge) names) }"

end
