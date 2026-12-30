theory Check_Bindings imports RustLight_Semantics.RL_Validation
begin

text \<open>All rejection cases must first parse successfully. Compare one change
  at a time against a working declaration or call.\<close>

definition test_binding where
  "test_binding files = map_option (check_definitions \<circ> build_genv)
    (parse_crate (map (map_prod (map import_octets) import_octets) files))"

ML \<open>
local
  val run = @{code test_binding}
  val bytes = Rustlight_Import.octets
  val contract = @{code wrapper_contract}
  fun test label expected src lib =
    let val files = ([], bytes src) ::
            (if lib = "" then [] else [([bytes "Rust_Source_BigInt"], bytes lib)])
        val result = run files
        val status = case result of NONE => "parse_failed" | SOME b => Bool.toString b
        val _ = writeln (space_implode "\t" ["binding",label,Bool.toString expected,status])
    in result = SOME expected end
  fun replace_text a b s =
    let val (left,right) = Substring.position a (Substring.full s)
    in if Substring.isEmpty right then error ("missing fixture text " ^ a)
       else Substring.string left ^ b ^ Substring.string (Substring.triml (size a) right) end
  val add = "fn f(x:u128)->u128 { u128::checked_add(x,1).unwrap() }"
  val divide = "fn f(x:u128,y:u128)->u128 { match x.checked_div(y) { None=>x,Some(q)=>q } }"
  val make = "fn f()->crate::Rust_Source_BigInt::Nat { crate::Rust_Source_BigInt::Nat::from_bigint(num_bigint::BigInt::from_bytes_be(num_bigint::Sign::Plus,&[1,2])) }"
  val fold = "fn f(x:&[u8])->u8 { x.iter().rev().fold(0u8,|n,b| n + *b) }"
  val tests = [
    test "add" true add "",
    test "shadowed integer" false ("struct u128; " ^ add) "",
    test "extra argument" false (replace_text "x,1" "x,1,2" add) "",
    test "wrong operand" false (replace_text "x,1" "x,true" add) "",
    test "bad extract" false (replace_text "unwrap()" "expect(true)" add) "",
    test "unsigned abs" false "fn f(x:u128)->u128{x.checked_abs().unwrap()}" "",
    test "option" true divide "",
    test "shadowed option" false ("struct Some(u128); " ^ divide) "",
    test "wrong pattern" false (replace_text "Some(q)" "Some(q,a)" divide) "",
    test "range" false "fn f()->u128{340282366920938463463374607431768211456u128}" "",
    test "fold" true fold "",
    test "wrong item" false (replace_text "[u8]" "[u32]" fold) "",
    test "wrong accumulator" false (replace_text "0u8" "true" fold) "",
    test "wrong method" false (replace_text ".rev()" ".rotate()" fold) "",
    test "wrapped bytes" true make contract,
    test "byte overflow" false (replace_text "[1,2]" "[1,256]" make) contract,
    test "wrong sign" false (replace_text "Sign::Plus" "Sign::Other" make) contract,
    test "shadowed dependency" false ("struct num_bigint; " ^ make) contract,
    test "wrong wrapper" false (replace_text "Nat::from_bigint" "Int::from_bigint" make) contract,
    test "wrong macro" false make (replace_text "self.0 + rhs.0" "self.0 - rhs.0" contract),
    test "wrong layout" false make (replace_text "Int(pub(crate) Integer)" "Int(pub(crate) BigInt)" contract),
    test "wrong trait" false make (replace_text "std::ops::Sub" "std::ops::Add" contract),
    test "missing import" false make (replace_text "use num_bigint::BigInt;" "" contract),
    test "bad ordinary body" false make (contract ^ "fn bad()->Integer { true }"),
    test "unrelated BigInt" false "fn f(x:BigInt)->BigInt{x}" "",
    test "unrelated arithmetic" false "struct Nat(u128); fn f(x:Nat,y:Nat)->Nat { x+y }" ""]
in val _ = if forall I tests then () else error "unexpected binding result" end
\<close>
end
