theory P4_Contract
  imports RustLight_TV.TV_Effects RustLight_Semantics.RL_Validation
begin

section \<open>First-order library entry contracts\<close>

text \<open>Two different descriptions are compiled from each interface. The
  first ranges over Rust values alone. The second is indexed by HOL values.
  Only outer shared references are supported. Fields and returns are owned.
  These combinators describe neither mutable loans nor reference counting.\<close>

definition p4_symbol :: "genv \<Rightarrow> string \<Rightarrow> sym_id" where
  "p4_symbol ge n = the (lookup_symbol (symbols ge) (source_bytes n))"
definition p4_path where "p4_path ge ns = map (p4_symbol ge) ns"

definition p4_atom :: "(rval \<Rightarrow> bool) \<Rightarrow> shape" where
  "p4_atom P s F v \<longleftrightarrow> F = {} \<and> P v"
definition p4_exact where "p4_exact v = p4_atom ((=) v)"
definition p4_bool where "p4_bool = p4_atom (\<lambda>v. \<exists>b. v = VBool b)"
definition p4_big where "p4_big pos = p4_atom (\<lambda>v. \<exists>i. v = VBigInt i \<and> (pos \<longrightarrow> 0 \<le> i))"
definition p4_machine where
  "p4_machine t = p4_atom (\<lambda>v. \<exists>i. v = VInt t i \<and> low_int t \<le> i \<and> i \<le> high_int t)"
definition p4_alt :: "shape \<Rightarrow> shape \<Rightarrow> shape" where
  "p4_alt P Q s F v \<longleftrightarrow> P s F v \<or> Q s F v"
definition p4_guard :: "bool \<Rightarrow> shape \<Rightarrow> shape" where
  "p4_guard b P s F v \<longleftrightarrow> b \<and> P s F v"
definition p4_exists :: "('a \<Rightarrow> shape) \<Rightarrow> shape" where
  "p4_exists P s F v \<longleftrightarrow> (\<exists>a. P a s F v)"

fun p4_fields :: "shape list \<Rightarrow> rval list obs" where
  "p4_fields [] s F vs \<longleftrightarrow> F = {} \<and> vs = []"
| "p4_fields (P # Ps) s F vs \<longleftrightarrow> (\<exists>x xs L H. vs = x # xs \<and>
     P s L x \<and> p4_fields Ps s H xs \<and> separated L H \<and> F = L \<union> H)"
definition p4_box :: "shape \<Rightarrow> shape" where
  "p4_box P s F v \<longleftrightarrow> (\<exists>h w H. v = VBox h \<and>
    at_nat (heap_cells s) h = Some (BoxValue w) \<and> P s H w \<and>
    separated {heap_root h} H \<and> F = insert (heap_root h) H)"
definition p4_tuple :: "shape list \<Rightarrow> shape" where
  "p4_tuple Ps s F v \<longleftrightarrow> (\<exists>vs. v = VTuple vs \<and> p4_fields Ps s F vs)"
definition p4_ctor :: "genv \<Rightarrow> string list \<Rightarrow> string \<Rightarrow> shape list \<Rightarrow> shape" where
  "p4_ctor ge path tag Ps s F v \<longleftrightarrow>
    (\<exists>vs. v = VCtor (p4_path ge path) (p4_symbol ge tag) vs \<and> p4_fields Ps s F vs)"

type_synonym p4_args = "(bool \<times> shape) list"
definition p4_arg :: "bool \<Rightarrow> shape \<Rightarrow> memory \<Rightarrow> rval \<Rightarrow> resources \<Rightarrow> bool" where
  "p4_arg ref P s v W \<longleftrightarrow> (if ref then
     (\<exists>p w F. v = VRef Shared p \<and> observes s p = ResVal w \<and> P s F w \<and>
       separated {p} F \<and> W = shared_places (insert p F))
    else (\<exists>F. P s F v \<and> W = own_places F))"
fun p4_arguments :: "p4_args \<Rightarrow> memory \<Rightarrow> rval list \<Rightarrow> resources \<Rightarrow> bool" where
  "p4_arguments [] s vs W \<longleftrightarrow> vs = [] \<and> W = own_places {}"
| "p4_arguments ((ref,P)#Ps) s vs W \<longleftrightarrow> (\<exists>v xs L H. vs = v#xs \<and>
    p4_arg ref P s v L \<and> p4_arguments Ps s xs H \<and> compatible L H \<and> W = join_resources L H)"

definition p4_calls :: "p4_args \<Rightarrow> call_scope" where
  "p4_calls Ps vs s \<longleftrightarrow> (\<exists>W. p4_arguments Ps s vs W \<and> resource_ok s W)"

text \<open>All old stack cells are preserved. All extra slots must be dead.
  Only input-owned cells may be consumed or returned. All other live return
  cells must be fresh. Any other new or consumed cell must be dead. The
  precise number of allocations and any reuse of input boxes are left open.\<close>

definition p4_frame :: "resources \<Rightarrow> memory \<Rightarrow> footprint \<Rightarrow> memory \<Rightarrow> bool" where
  "p4_frame W s H t \<longleftrightarrow>
    (\<exists>n. stack_slots t = stack_slots s @ replicate n StackDead) \<and>
    length (heap_cells s) \<le> length (heap_cells t) \<and>
    agrees_on (shared W) s t \<and> separated H (shared W) \<and>
    resource_ok t (own_places H) \<and> H \<subseteq> owned W \<union> fresh_heap s \<and>
    (\<forall>i < length (heap_cells t).
       if i < length (heap_cells s) \<and> heap_root i \<notin> owned W
       then heap_cells t ! i = heap_cells s ! i
       else heap_root i \<in> H \<or> heap_cells t ! i = HeapDead)"

definition p4_spec :: "p4_args \<Rightarrow> ('a \<Rightarrow> p4_args) \<Rightarrow> shape \<Rightarrow> ('b \<Rightarrow> shape) \<Rightarrow> ('a,'b) fn_spec" where
  "p4_spec ds ins result out = return_spec (\<lambda>_. True) (p4_calls ds)
    (\<lambda>x vs s. \<exists>W. p4_arguments (ins x) s vs W \<and> resource_ok s W)
    (\<lambda>y v t. \<exists>H. out y t H v \<and> result t H v)
    (\<lambda>vs s v t. \<forall>W. p4_arguments ds s vs W \<and> resource_ok s W \<longrightarrow>
      (\<exists>H. result t H v \<and> p4_frame W s H t))"

definition p4_import where
  "p4_import files = import_term (library_files files)"

end
