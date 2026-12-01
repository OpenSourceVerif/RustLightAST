theory RL_Ident
  imports "HOL-Library.Word"
begin

type_synonym byte = "8 word"
type_synonym sym_id = nat
type_synonym path_id = "sym_id list"
type_synonym tyvar_id = nat
type_synonym trait_id = path_id

datatype ident = Raw sym_id | Local sym_id nat | Global path_id | Gen nat
datatype mut = Shared | Mut
datatype vis = Priv | Pub | PubCrate
datatype lt = LtStatic | LtAnon | LtNamed sym_id
datatype member = NamedField sym_id | TupleIdx nat
datatype derive = DClone | DCopy | DPartialEq | DEq | DDebug
datatype attr = Derive "derive list" | Inline

text \<open>A symbol is the zero-based position of its spelling. Appending a fresh
  spelling preserves every previously allocated ID. Start with initial_symtab
  so that builtins have the same IDs in every crate.\<close>

datatype symtab = SymTab "byte list list"

fun spelling :: "symtab \<Rightarrow> sym_id \<Rightarrow> byte list option" where
  "spelling (SymTab names) i = (if i < length names then Some (names ! i) else None)"

fun find_name :: "byte list \<Rightarrow> byte list list \<Rightarrow> sym_id option" where
  "find_name name [] = None"
| "find_name name (n # ns) = (if name = n then Some 0 else map_option Suc (find_name name ns))"

fun lookup_symbol :: "symtab \<Rightarrow> byte list \<Rightarrow> sym_id option" where
  "lookup_symbol (SymTab names) name = find_name name names"

fun intern :: "symtab \<Rightarrow> byte list \<Rightarrow> symtab \<times> sym_id" where
  "intern (SymTab names) name = (case find_name name names of
     Some i \<Rightarrow> (SymTab names, i) | None \<Rightarrow> (SymTab (names @ [name]), length names))"

definition SYM_CLONE :: sym_id where "SYM_CLONE = 0"
definition SYM_COPY :: sym_id where "SYM_COPY = 1"
definition SYM_BOX :: sym_id where "SYM_BOX = 2"
definition SYM_RC :: sym_id where "SYM_RC = 3"
definition SYM_IDENTITY :: sym_id where "SYM_IDENTITY = 4"

definition initial_symtab :: symtab where
  "initial_symtab = SymTab (map (map (word_of_nat \<circ> of_char))
    [''clone'', ''Copy'', ''Box'', ''Rc'', ''identity''])"

end
