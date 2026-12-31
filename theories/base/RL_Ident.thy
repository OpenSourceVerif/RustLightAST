theory RL_Ident
  imports "HOL-Library.Word"
begin

datatype byte = Byte (byte_word: "8 word")

definition byte_of_char :: "char \<Rightarrow> byte" where
  "byte_of_char c = Byte (word_of_nat (of_char c))"

definition char_of_byte :: "byte \<Rightarrow> char" where
  "char_of_byte b = char_of (unat (byte_word b))"

datatype ast_index = AstIndex (index_word: "64 word")
type_synonym sym_id = ast_index

instantiation ast_index :: "{zero,numeral}"
begin

definition zero_ast_index where "0 = AstIndex 0"
definition one_ast_index where "1 = AstIndex 1"
definition plus_ast_index where "a + b = AstIndex (index_word a + index_word b)"

instance by standard (simp add: plus_ast_index_def add.assoc)
end

definition index_value :: "ast_index \<Rightarrow> nat" where
  "index_value i = unat (index_word i)"

definition checked_index :: "nat \<Rightarrow> ast_index option" where
  "checked_index n = (if integer_of_nat n < 2 ^ 64 then Some (AstIndex (word_of_nat n)) else None)"

type_synonym path_id = "sym_id list"
type_synonym tyvar_id = ast_index
type_synonym trait_id = path_id

datatype path_ref = PathRef (written_path: path_id) (resolved_path: "path_id option")

abbreviation source_path :: "path_id \<Rightarrow> path_ref" where
  "source_path p \<equiv> PathRef p None"

datatype ident = Raw sym_id | Local sym_id ast_index | Global sym_id path_id | Gen ast_index
datatype mut = Shared | Mut
datatype vis = Priv | Pub | PubCrate
datatype lt = LtStatic | LtAnon | LtNamed sym_id
datatype member = NamedField sym_id | TupleIdx ast_index
datatype derive = DClone | DCopy | DPartialEq | DEq | DDebug | DPartialOrd | DOrd
datatype lint_path = LintPath "string list"
datatype lint_settings = LintSettings "lint_path list" "byte list option"
datatype attr = Derive "derive list" | Inline | Allow lint_settings | ReprTransparent | CfgTest | TestAttr

text \<open>A symbol is the zero-based position of its spelling. Appending a fresh
  spelling preserves every previously allocated ID. Start with initial_symtab
  so that builtins have the same IDs in every crate.\<close>

datatype symtab = SymTab "byte list list"

definition same_bytes :: "byte list \<Rightarrow> byte list \<Rightarrow> bool" where
  "same_bytes xs ys = (xs = ys)"

definition index_next :: "ast_index \<Rightarrow> ast_index option" where
  "index_next i = checked_index (Suc (index_value i))"

definition at_index :: "'a list \<Rightarrow> ast_index \<Rightarrow> 'a option" where
  "at_index xs i = (if index_value i < length xs then Some (xs ! index_value i) else None)"

fun spelling :: "symtab \<Rightarrow> sym_id \<Rightarrow> byte list option" where
  "spelling (SymTab names) i = at_index names i"

text \<open>Return the first matching position, or the position for insertion.
  Exhausting the index space propagates failure without changing the table.\<close>

fun symbol_position :: "byte list \<Rightarrow> ast_index \<Rightarrow> byte list list \<Rightarrow> (sym_id \<times> bool) option" where
  "symbol_position name i [] = Some (i, False)"
| "symbol_position name i (n # ns) = (if same_bytes name n then Some (i, True)
     else Option.bind (index_next i) (\<lambda>j. symbol_position name j ns))"

fun lookup_symbol :: "symtab \<Rightarrow> byte list \<Rightarrow> sym_id option" where
  "lookup_symbol (SymTab names) name = (case symbol_position name 0 names of
     Some (i, True) \<Rightarrow> Some i | _ \<Rightarrow> None)"

fun intern :: "symtab \<Rightarrow> byte list \<Rightarrow> (symtab \<times> sym_id) option" where
  "intern (SymTab names) name = map_option
    (\<lambda>(i, found). (SymTab (if found then names else names @ [name]), i))
    (symbol_position name 0 names)"

definition SYM_CLONE :: sym_id where "SYM_CLONE = 0"
definition SYM_COPY :: sym_id where "SYM_COPY = 1"
definition SYM_BOX :: sym_id where "SYM_BOX = 2"
definition SYM_RC :: sym_id where "SYM_RC = 3"
definition SYM_IDENTITY :: sym_id where "SYM_IDENTITY = 4"

definition initial_symtab :: symtab where
  "initial_symtab = SymTab (map (map byte_of_char)
    [''clone'', ''Copy'', ''Box'', ''Rc'', ''identity''])"

end
