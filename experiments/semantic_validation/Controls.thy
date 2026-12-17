theory Controls
  imports RustLight_Semantics.RL_Validation
begin

text \<open>These are evaluator controls. Do not run the divergent function on
  the native side or count the ill-borrowed program as a Rust observation.\<close>
ML \<open>
local
  val run = @{code validate_batch}
  val bytes = Rustlight_Import.octets
  fun check (name,text,expected) =
    let val r = run 40 [([],bytes text)] [bytes "f"]
    in case r of
      SOME [(tag,_)] => if tag = expected then name ^ "\t" ^ string_of_int tag
                        else error (name ^ " unexpected tag " ^ string_of_int tag)
      | _ => error (name ^ " was not parsed")
    end
  val controls = [
    ("timeout","fn f()->bool { loop {} }",14),
    ("stuck","fn f()->u8 { let x=Box::new(1u8); let y=x; *x }",15),
    ("panic","fn f()->bool { panic!(\"p\") }",0),
    ("type_error","fn f()->u8 { false }",18),
    ("missing_impl","trait T {} fn g<X:T>(x:X)->X{x} fn f()->bool{g(true)}",18),
    ("ambiguous_impl","trait T {} impl T for bool {} impl T for bool {} fn g<X:T>(x:X)->X{x} fn f()->bool{g(true)}",18),
    ("unsatisfied_super","trait A{} trait T:A{} impl T for bool{} fn g<X:T>(x:X)->X{x} fn f()->bool{g(true)}",18),
    ("circular","trait T{} impl<X:T> T for X{} fn g<X:T>(x:X)->X{x} fn f()->bool{g(true)}",18)]
in val _ = File.write (Path.explode "controls.tsv") (cat_lines (map check controls) ^ "\n") end
\<close>
end
