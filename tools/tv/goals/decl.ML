(* Serialize the declared type, including variable sharing and sorts. *)
fun p4_list xs = "[" ^ commas xs ^ "]"
fun p4_string s = quote (String.translate (fn #"\\" => "\\\\" | #"\"" => "\\\"" | c => String.str c) s)
fun p4_type (Type (c,ts)) = p4_list (p4_string c :: map p4_type ts)
  | p4_type (TVar ((v,i),s)) = p4_list [p4_string "?", p4_string v, string_of_int i, p4_list (map p4_string s)]
  | p4_type (TFree (v,s)) = p4_list [p4_string "'", p4_string v, p4_list (map p4_string s)]
fun p4_source thy name =
  let
    val T = Sign.the_const_type thy name
    val body = YXML.string_of_body (Term_XML.Encode.typ T)
    val _ = Thm.cterm_of (Proof_Context.init_global thy) (Const (name,T))
  in space_implode "\t" [name,SHA1.rep (SHA1.digest body), p4_type T] ^ "\n" end
