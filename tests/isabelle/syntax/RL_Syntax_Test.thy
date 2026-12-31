theory RL_Syntax_Test
  imports "RustLight_Syntax.RL_Syntax_Util"
begin

text \<open>Each example extends the predefined symbols in declaration order.\<close>

definition sample_names :: "string list \<Rightarrow> symtab" where
  "sample_names ns = fold (\<lambda>s tab. fst (the (intern tab (map byte_of_char s)))) ns initial_symtab"

abbreviation bare :: "ekind \<Rightarrow> expr" where "bare k \<equiv> Expr k None"
abbreviation var :: "sym_id \<Rightarrow> expr" where "var s \<equiv> bare (EVar (Raw s))"
abbreviation binding :: "sym_id \<Rightarrow> pat" where "binding s \<equiv> PVar Shared (Raw s)"
abbreviation tail_block :: "expr \<Rightarrow> blk" where "tail_block e \<equiv> Body [] (Some e)"

definition max_u32_crate :: crate where
  "max_u32_crate =
    (let t = TyInt U32;
         sig = FnSig 5 [] [(binding 6,t), (binding 7,t)] (Some t) [];
         cond = bare (EBinOp OpGe (var 6) (var 7));
         body = tail_block (bare (EIf cond (tail_block (var 6)) (Some (var 7))))
     in Crate (sample_names [''max_u32'', ''x'', ''y''])
          [Module [] [IFn (FnDecl [] Pub sig body)]])"

lemma level0_max_u32: "wf_mono_crate max_u32_crate = True" by eval

text \<open>The two enum declarations and flags_all follow IntegratedTree_Test.rs.
  The recursive edges of FTNode go through Box and reference FlagTree by path.\<close>

definition flag_crate :: crate where
  "flag_crate =
    (let pair = TyAdt (source_path [5]) []; tree = TyAdt (source_path [7]) [];
         pair_decl = IEnum [Derive [DClone]] Pub 5 [] []
           [(6, FTuple [(Priv, TyBool), (Priv, TyBool)])];
         tree_decl = IEnum [Derive [DClone]] Pub 7 [] []
           [(8, FTuple [(Priv,pair)]),
            (9, FTuple [(Priv,TyBox tree), (Priv,pair), (Priv,TyBox tree)])];
         clone = (\<lambda>s. bare (EMethod (var s) SYM_CLONE [] [] None));
         sig = FnSig 10 [] [(binding 11,pair)] (Some TyBool) [];
         body = Body [SLet (PCtor (source_path [5,6]) (Some [binding 12,binding 13])) None (Some (var 11))]
                     (Some (bare (EBinOp OpAnd (clone 12) (clone 13))))
     in Crate (sample_names [''FlagPair'', ''Flags'', ''FlagTree'', ''FTLeaf'', ''FTNode'',
                            ''flags_all'', ''x0'', ''x'', ''y''])
          [Module [] [pair_decl, tree_decl, IFn (FnDecl [] Pub sig body)]])"

lemma level1_flag_tree: "wf_mono_crate flag_crate = True" by eval

definition sample_body :: "expr \<Rightarrow> crate" where
  "sample_body e = Crate (sample_names [''test''])
     [Module [] [IFn (FnDecl [] Priv (FnSig 5 [] [] None []) (tail_block e))]]"

lemma reject_loop: "wf_mono_crate (sample_body (bare (ELoop (Body [] None)))) = False" by eval

lemma reject_trait_call:
  "wf_mono_crate (sample_body (bare (EBoxNew None (bare (ETraitCall [8] TyBool 9 [] []))))) = False"
  by eval

lemma reject_reserved_slots:
  "\<not> wf_mono_crate (sample_body (Expr (EPanic None) (Some (TyBox (TyVar 0))))) \<and>
   \<not> wf_mono_crate (sample_body (bare (ECall (var 5) [TyBool] []))) \<and>
   \<not> wf_mono_crate (sample_body (bare (EBlock (Body [SContinue] None)))) \<and>
   \<not> wf_mono_crate (sample_body (mk_while (var 5) (Body [] None))) \<and>
   \<not> wf_mono_crate (sample_body (bare (EWhile (var 5) (Body [] None)))) \<and>
   \<not> wf_mono_item (IMod Priv 6 (Some [IAlias Priv 7 [GPType 0 []] [] TyBool])) \<and>
   \<not> wf_mono_stmt (SLocalFn (FnDecl [] Priv (FnSig 5 [] [] None [WType TyBool []]) (Body [] None)))"
  by eval

lemma builtin_symbols:
  "lookup_symbol initial_symtab (map byte_of_char ''clone'') = Some SYM_CLONE \<and>
   spelling initial_symtab SYM_COPY = Some (map byte_of_char ''Copy'') \<and>
   spelling initial_symtab SYM_BOX = Some (map byte_of_char ''Box'') \<and>
   spelling initial_symtab SYM_RC = Some (map byte_of_char ''Rc'') \<and>
   spelling initial_symtab SYM_IDENTITY = Some (map byte_of_char ''identity'')"
  by eval

lemma intern_reuses_id:
  "(let name = map byte_of_char ''tree''; (tab,i) = the (intern initial_symtab name)
    in spelling tab i = Some name \<and> intern tab name = Some (tab,i))"
  by eval

lemma scoped_traversal:
  "(let e = bare (EBlock (Body [SLet (binding 6) None (Some (var 7))]
                           (Some (bare (EBoxNew None (var 6))))))
    in free_vars e = [Raw 7] \<and> map_expr id e = e \<and>
       fold_expr (\<lambda>_ ns. Suc (sum_list ns)) e = 4)"
  by eval

end
