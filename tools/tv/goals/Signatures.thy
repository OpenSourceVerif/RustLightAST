theory Signatures
  imports RustLight_Semantics.RL_Validation
begin

text \<open>The actual generic binders remain abstract. Resolving a signature
  here does not certify any instantiation or establish coverage.\<close>
fun p4_signature where
  "p4_signature ge p (FnDecl attrs vis (FnSig n gs xs ret ws) b) =
    (let tab = symbols ge; sig = FnSig n gs xs ret ws;
         ids = formal_ids gs; theta = zip ids (map TyVar ids);
         norm = signature_at ge (fn_module ge p) theta None sig;
         fields = (case norm of Some (TyDynFn ts u) \<Rightarrow> map (type_text tab) (u # ts) | _ \<Rightarrow> [])
     in map String.implode ([path_text tab p, vis_text vis, signature_text tab sig,
         comma_join (map (name_text tab) ids), where_text tab ws] @ fields))"

fun p4_method where
  "p4_method ge p vis (FnSig n gs xs ret ws) =
   (let tab = symbols ge; sig = FnSig n gs xs ret ws; ids = formal_ids gs;
        norm = signature_at ge (butlast p) (zip ids (map TyVar ids)) (Some TySelf) sig;
        fields = (case norm of Some (TyDynFn ts u) \<Rightarrow> map (type_text tab) (u # ts) | _ \<Rightarrow> [])
    in map String.implode ([path_text tab (p @ [n]), vis_text vis, signature_text tab sig,
       comma_join (''Self'' # map (name_text tab) ids), where_text tab ws] @ fields))"

fun p4_methods where
  "p4_methods ge p (ITrait _ vis _ [] _ _ methods) = map (p4_method ge p vis) methods"
| "p4_methods _ _ _ = []"

definition p4_variant where
  "p4_variant ge p a fs = (let
      tab = symbols ge; ids = (case map_of (adt_table ge) a of
        None \<Rightarrow> [] | Some i \<Rightarrow> formal_ids (adt_formals i));
      resolved = applied_ctor ge p (map TyVar ids);
      mark = (case fs of FNamed _ \<Rightarrow> ''named'' | _ \<Rightarrow> ''positional'')
    in map String.implode ([path_text tab a,name_text tab (last p),
        comma_join (map (name_text tab) ids), mark] @
        (case resolved of None \<Rightarrow> [''?''] | Some (_,ts,_) \<Rightarrow> map (type_text tab) ts)))"

definition p4_extract where
  "p4_extract files = do {
     c \<leftarrow> parse_crate (map (map_prod (map import_octets) import_octets) (library_files files));
     let ge = build_genv c;
     Some (map (\<lambda>(p,f). p4_signature ge p f) (fn_table ge) @
           concat (map (\<lambda>(p,t). p4_methods ge p t) (trait_table ge)),
           map (\<lambda>(p,a,fs). p4_variant ge p a fs) (ctor_table ge)) }"

ML \<open>
val _ = let
  val run = @{code p4_extract}
  val base = Path.explode (getenv "P4_WORK")
  val octets = Rustlight_Import.octets
  fun row s = case space_explode "\t" s of [key,path] =>
    let val files = Rustlight_Import.inputs (Path.explode path)
          |> map (fn (ps,f) => (map octets ps,octets (File.read f)))
        val (status,rows,variants) = case run files of NONE => ("parse_failed",[],[])
          | SOME (fs,vs) => ("parsed",fs,vs)
        val _ = File.append (base + Path.basic "receipts.tsv")
          (space_implode "\t" [key,status,string_of_int (length rows)] ^ "\n")
        fun encode fields = space_implode "\t" (key :: fields) ^ "\n"
    in File.append (base + Path.basic "variants.tsv") (implode (map encode variants));
       File.append (base + Path.basic "signatures.tsv") (implode (map encode rows)) end
   | _ => error "bad library record"
in List.app row (File.read_lines (base + Path.basic "in.tsv")) end
\<close>
end
