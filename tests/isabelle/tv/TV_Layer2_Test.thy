theory TV_Layer2_Test
  imports "RustLight_TV.TV_Next" TV_Peano_Source
begin

definition base_program where
  "base_program = (do {
    c \<leftarrow> parse_crate [([], source_bytes stage1_module)];
    let ge = build_genv c;
    r \<leftarrow> resolve_crate ge c;
    t \<leftarrow> elaborate_crate ge r;
    Some (linked_genv t) })"
definition be where "be = the base_program"
definition bsym where "bsym n = the (lookup_symbol (symbols be) (source_bytes n))"
abbreviation ep where "ep \<equiv> [bsym ''next_nat'']"

abbreviation nat_path where "nat_path \<equiv> [bsym ''Nat'']"
abbreviation suc_path where "suc_path \<equiv> nat_path @ [bsym ''Suc'']"
abbreviation nat_ty where "nat_ty \<equiv> TyAdt (PathRef nat_path (Some nat_path)) []"

text \<open>The only evaluated obligation is the exact frontend link, including
  the generated expression, parameter passing mode and constructor lookup.\<close>
lemma peano_frontend:
  "base_program = Some be \<and>
   list_all (\<lambda>n. lookup_symbol (symbols be) (source_bytes n) \<noteq> None)
     [''Nat'', ''ZeroNat'', ''Suc'', ''next_nat'', ''n'', ''Box'', ''new''] \<and>
   bsym ''ZeroNat'' \<noteq> bsym ''Suc'' \<and>
   prepare_call be ep [] = Some (be,[],[],[(PVar Shared (Local (bsym ''n'') (AstIndex 0)),nat_ty)],
      peano_layout.next_block (PathRef suc_path (Some suc_path))
        (TyDynFn [TyBox nat_ty] nat_ty) (TyBox nat_ty) nat_ty
        (Some [bsym ''Box'',bsym ''new'']) (bsym ''n'') (AstIndex 0)) \<and>
   \<not> copy_ty be nat_ty \<and>
   function_context be suc_path = None \<and>
   prepare_call be suc_path [] = None \<and>
   map_of (const_table be) suc_path = None \<and>
   map_of (ctor_table be) suc_path =
     Some (nat_path, FTuple [(Priv,TyContainer [bsym ''Box''] CBox nat_ty)])"
  by eval

lemmas peano_facts = peano_frontend[THEN conjunct2, THEN conjunct2]
interpretation BaseNat: peano_layout nat_path "bsym ''ZeroNat''" "bsym ''Suc''"
  by unfold_locales (rule peano_facts[THEN conjunct1])

theorem next_nat_validated:
  "validates_entry be ep BaseNat.calls next_nat BaseNat.contract"
  unfolding next_nat_def[abs_def]
  apply (rule BaseNat.next_correct[OF peano_facts[THEN conjunct2, THEN conjunct1],
    where field="(Priv,TyContainer [bsym ''Box''] CBox nat_ty)"])
  using peano_facts by auto

lemmas next_nat_ioe = BaseNat.chain_result[OF next_nat_validated]

end
