theory RL_Instances
  imports RL_Typing
begin

section \<open>Type schemes and closed-world static selection\<close>

text \<open>The Rust declaration remains generic. Only the fresh inference variables
  of the current use are unified. None of these variables is a source binder.\<close>

definition instantiate_i :: "gparam list \<Rightarrow> ty list \<Rightarrow> ty_context infer" where
  "instantiate_i gs ts = do {
     us \<leftarrow> (if ts = [] then list_i (\<lambda>_. fresh_ivar IKGeneral) (formal_ids gs) else pure_i ts);
     lift_i (type_args gs us) }"

fun signature_at :: "genv \<Rightarrow> path_id \<Rightarrow> ty_context \<Rightarrow> ty option \<Rightarrow> fn_sig \<Rightarrow> ty option" where
  "signature_at ge m theta self (FnSig n gs args ret ws) = do {
     let norm = type_at ge m theta self;
     ts \<leftarrow> ty_map_options (norm \<circ> snd) args;
     t \<leftarrow> norm (case_option TyUnit id ret); Some (TyDynFn ts t) }"

type_synonym trait_goal = "trait_id \<times> ty"
type_synonym impl_instance = "path_id \<times> ty_context \<times> gparam list \<times> wpred list \<times> ty \<times> fn_decl list"

fun match_impl :: "genv \<Rightarrow> trait_id \<Rightarrow> ty \<Rightarrow> (path_id \<times> item) \<Rightarrow> impl_instance option" where
  "match_impl ge tr t (m,IImpl _ gs (Some (TyAdt name [])) head ws fs) =
    (if \<not> list_all is_method fs \<or> lookup_path ge (trait_table ge) m (written_path name) \<noteq> Some tr then None else do {
       (env,s) \<leftarrow> run_infer (do {
         theta \<leftarrow> instantiate_i gs [];
         pat \<leftarrow> lift_i (type_at ge m theta None head);
         unify_ty pat t; pure_i theta }) empty_istate;
       let theta = map (map_prod id (resolve_ivar s)) env;
       if list_all (ground_type \<circ> snd) theta then Some (m,theta,gs,ws,head,impl_functions fs) else None })"
| "match_impl _ _ _ _ = None"

definition select_impl :: "genv \<Rightarrow> trait_id \<Rightarrow> ty \<Rightarrow> impl_instance option" where
  "select_impl ge tr t = (case List.map_filter (match_impl ge tr t) (impl_table ge) of
     [x] \<Rightarrow> Some x | _ \<Rightarrow> None)"

fun sized_type :: "ty \<Rightarrow> bool" where
  "sized_type (TyDynFn _ _) = False" | "sized_type (TySlice _) = False"
| "sized_type TyStr = False" | "sized_type _ = True"

fun builtin_copy :: "genv \<Rightarrow> ty \<Rightarrow> bool" where
  "builtin_copy ge TyUnit = True" | "builtin_copy ge TyBool = True"
| "builtin_copy ge (TyInt _) = True" | "builtin_copy ge (TyRef _ Shared _) = True"
| "builtin_copy ge (TyTuple ts) = list_all (builtin_copy ge) ts"
| "builtin_copy ge (TyArray t _) = builtin_copy ge t"
| "builtin_copy ge (TyPhantom _) = True"
| "builtin_copy ge (TyAdt p ts) = (case Option.bind (resolved_path p) (map_of (adt_table ge)) of
      None \<Rightarrow> GivenCopy (TyAdt p ts) \<in> set (given_bounds ge) | Some i \<Rightarrow> derives DCopy i \<and> list_all (builtin_copy ge) ts)"
| "builtin_copy ge _ = False"

text \<open>Lifetime predicates are discharged by the trusted Rust frontend.
  A local trait shadows the identically named prelude item.\<close>
fun bound_goals :: "genv \<Rightarrow> path_id \<Rightarrow> ty \<Rightarrow> bound \<Rightarrow> trait_goal list option" where
  "bound_goals ge m t (BLifetime _) = Some []"
| "bound_goals ge m t (BTrait p args) = (if args \<noteq> [] then None else
     case lookup_path_hits ge (trait_table ge) m p of [tr] \<Rightarrow> Some [(tr,t)]
       | [] \<Rightarrow> (if (case path_names (symbols ge) p of
             [''Clone''] \<Rightarrow> cloneable ge t | [''Sized''] \<Rightarrow> sized_type t
           | [''Copy''] \<Rightarrow> builtin_copy ge t | _ \<Rightarrow> False)
         then Some [] else None)
       | _ \<Rightarrow> None)"

definition requirements ::
  "genv \<Rightarrow> path_id \<Rightarrow> ty_context \<Rightarrow> ty option \<Rightarrow> gparam list \<Rightarrow> wpred list \<Rightarrow> trait_goal list option" where
  "requirements ge m theta self gs ws = (let
      bounds = (\<lambda>t bs. map_option concat (ty_map_options (bound_goals ge m t) bs))
    in do {
      xs \<leftarrow> ty_map_options (\<lambda>g. case g of GPLifetime _ \<Rightarrow> Some []
        | GPType n bs \<Rightarrow> do { t \<leftarrow> map_of theta n; if ground_type t \<and> sized_type t then bounds t bs else None }) gs;
      ys \<leftarrow> ty_map_options (\<lambda>w. case w of WLifetime _ _ \<Rightarrow> Some []
        | WType u bs \<Rightarrow> do { t \<leftarrow> type_at ge m theta self u; bounds t bs }) ws;
      Some (concat (xs @ ys)) })"

fun method_symbol :: "fn_sig \<Rightarrow> sym_id" where "method_symbol (FnSig n _ _ _ _) = n"

definition subgoals_for :: "genv \<Rightarrow> trait_goal \<Rightarrow> trait_goal list option" where
  "subgoals_for ge goal = (case goal of (tr,t) \<Rightarrow> do {
    (m,theta,gs,ws,_,fs) \<leftarrow> select_impl ge tr t;
    item \<leftarrow> map_of (trait_table ge) tr;
    case item of ITrait _ _ _ [] supers predicates methods \<Rightarrow> do {
      let ns = map method_symbol methods; let ms = map function_name fs;
      if distinct ns \<and> distinct ms \<and> set ns = set ms then do {
        xs \<leftarrow> requirements ge m theta (Some t) gs ws;
        ys \<leftarrow> requirements ge (butlast tr) [] (Some t) [] predicates;
        zs \<leftarrow> ty_map_options (bound_goals ge (butlast tr) t) supers;
        Some (remdups (xs @ ys @ concat zs)) } else None }
    | _ \<Rightarrow> None })"

text \<open>A depth-first search marks a goal solved only after its prerequisites.
  Reject cycles, missing implementations and overlapping heads. Reuse common
  ancestors in a diamond of supertraits. Exhaustion never supplies evidence.\<close>
fun solve_traits :: "nat \<Rightarrow> genv \<Rightarrow> trait_goal list \<Rightarrow> trait_goal list \<Rightarrow> trait_goal list \<Rightarrow> trait_goal list option" where
  "solve_traits fuel ge path done todo = (case todo of [] \<Rightarrow> Some done | x # xs \<Rightarrow>
    case fuel of 0 \<Rightarrow> None | Suc k \<Rightarrow>
      if x \<in> set done \<or> GivenTrait (fst x) (snd x) \<in> set (given_bounds ge) then solve_traits k ge path done xs else
      if x \<in> set path then None else do {
         ys \<leftarrow> subgoals_for ge x;
         checked \<leftarrow> solve_traits k ge (x # path) done ys;
         solve_traits k ge path (x # checked) xs })"

definition admissible :: "genv \<Rightarrow> trait_goal list option \<Rightarrow> bool" where
  "admissible ge goals = (case goals of None \<Rightarrow> False | Some [] \<Rightarrow> True | Some xs \<Rightarrow>
     solve_traits (Suc (length xs + (1 + length (impl_table ge)) * (1 + length (trait_table ge))
       + sum_list (map (size \<circ> snd) xs))) ge [] [] xs \<noteq> None)"

fun allowed_signature :: "genv \<Rightarrow> path_id \<Rightarrow> ty_context \<Rightarrow> ty option \<Rightarrow> fn_sig \<Rightarrow> bool" where
  "allowed_signature ge m theta self (FnSig n gs args ret ws) =
     admissible ge (requirements ge m theta self gs ws)"

definition trait_signature :: "genv \<Rightarrow> trait_id \<Rightarrow> sym_id \<Rightarrow> fn_sig option" where
  "trait_signature ge tr n = do { item \<leftarrow> map_of (trait_table ge) tr;
     case item of ITrait _ _ _ [] _ _ methods \<Rightarrow> map_of (map (\<lambda>s. (method_symbol s,s)) methods) n
       | _ \<Rightarrow> None }"

definition method_instance ::
  "genv \<Rightarrow> trait_id \<Rightarrow> ty \<Rightarrow> sym_id \<Rightarrow> ty list \<Rightarrow> (path_id \<times> ty_context \<times> fn_decl) option" where
  "method_instance ge tr t n ts = do {
     decl \<leftarrow> trait_signature ge tr n;
     (m,base,gs,ws,_,fs) \<leftarrow> select_impl ge tr t;
     f \<leftarrow> map_of (map (\<lambda>f. (function_name f,f)) fs) n;
     case (decl,f) of (FnSig _ ds _ _ _,FnDecl _ _ (FnSig _ params args ret preds) _) \<Rightarrow> do {
       let sig = FnSig n params args ret preds;
       d \<leftarrow> type_args ds ts; env \<leftarrow> type_args params ts;
       let theta = env @ base;
       a \<leftarrow> signature_at ge (butlast tr) d (Some t) decl;
       b \<leftarrow> signature_at ge m theta (Some t) sig;
       if a = b \<and> admissible ge (Some [(tr,t)]) \<and>
            allowed_signature ge (butlast tr) d (Some t) decl \<and> allowed_signature ge m theta (Some t) sig
       then Some (m,theta,f) else None } }"

section \<open>Checking a definition under its declared bounds\<close>

text \<open>The path [mark,n] denotes a rigid type parameter, distinct from
  inference variables and from all declared ADTs. The marker is outside the
  source symbol table. Local function addresses have three components.
  These types are used only for checking, never for execution.\<close>
definition rigid_params :: "genv \<Rightarrow> gparam list \<Rightarrow> ty_context option" where
  "rigid_params ge gs = do {
     mark \<leftarrow> block_marker (symbols ge);
     type_args gs (map (\<lambda>n. TyAdt (PathRef [n] (Some [mark,n])) []) (formal_ids gs)) }"

fun assume_bound :: "nat \<Rightarrow> genv \<Rightarrow> path_id \<Rightarrow> ty \<Rightarrow> bound \<Rightarrow> given_bound list option" where
  "assume_bound fuel ge m t (BLifetime _) = Some []"
| "assume_bound fuel ge m t (BTrait p args) = (if args \<noteq> [] then None else
    case lookup_path_hits ge (trait_table ge) m p of
       [tr] \<Rightarrow> (case fuel of 0 \<Rightarrow> None | Suc k \<Rightarrow> do {
          item \<leftarrow> map_of (trait_table ge) tr;
          case item of ITrait _ _ _ [] supers predicates _ \<Rightarrow> do {
             let m' = butlast tr;
             inherited \<leftarrow> ty_map_options (assume_bound k ge m' t) supers;
             implied \<leftarrow> ty_map_options (\<lambda>w. case w of WLifetime _ _ \<Rightarrow> Some []
               | WType u bs \<Rightarrow> do {
                   a \<leftarrow> type_at ge m' [] (Some t) u;
                   map_option concat (ty_map_options (assume_bound k ge m' a) bs) }) predicates;
             Some (GivenTrait tr t # concat (inherited @ implied)) } | _ \<Rightarrow> None })
     | [] \<Rightarrow> (case path_names (symbols ge) p of
          [''Clone''] \<Rightarrow> Some [GivenClone t]
        | [''Copy''] \<Rightarrow> Some [GivenCopy t,GivenClone t]
        | [''Sized''] \<Rightarrow> if sized_type t then Some [] else None
        | _ \<Rightarrow> None)
     | _ \<Rightarrow> None)"

definition definition_scope :: "genv \<Rightarrow> path_id \<Rightarrow> ty_context \<Rightarrow> ty option \<Rightarrow>
    gparam list \<Rightarrow> wpred list \<Rightarrow> genv option" where
  "definition_scope ge m theta self gs ws = (let
      bounds = (\<lambda>t bs. map_option concat (ty_map_options
        (assume_bound (length (trait_table ge)) ge m t) bs))
    in do {
      xs \<leftarrow> ty_map_options (\<lambda>g. case g of GPLifetime _ \<Rightarrow> Some []
        | GPType n bs \<Rightarrow> do { t \<leftarrow> map_of theta n; bounds t bs }) gs;
      ys \<leftarrow> ty_map_options (\<lambda>w. case w of WLifetime _ _ \<Rightarrow> Some []
        | WType u bs \<Rightarrow> do { t \<leftarrow> type_at ge m theta self u; bounds t bs }) ws;
      Some (ge\<lparr>given_bounds := remdups (concat (xs @ ys)), late_types := True\<rparr>) })"

text \<open>An abstract receiver has a declaration, but may have no local
  implementation. Retain the declaring trait and check its method bounds.
  Concrete calls must still select and check a unique matching impl.\<close>
definition method_available :: "genv \<Rightarrow> trait_id \<Rightarrow> ty \<Rightarrow> sym_id \<Rightarrow> ty list \<Rightarrow> bool" where
  "method_available ge tr t n ts = (if GivenTrait tr t \<in> set (given_bounds ge) then
      (case trait_signature ge tr n of Some (FnSig _ ds args rt ws) \<Rightarrow>
         (case type_args ds ts of Some theta \<Rightarrow>
             allowed_signature ge (butlast tr) theta (Some t) (FnSig n ds args rt ws)
          | None \<Rightarrow> False)
       | None \<Rightarrow> False)
    else method_instance ge tr t n ts \<noteq> None)"

end
