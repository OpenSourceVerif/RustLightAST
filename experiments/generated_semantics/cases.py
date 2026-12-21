"""Project generated ADTs and apply returned functions at scalar entry points."""
from pathlib import Path
import shutil, sys

corpus, suite = map(Path, sys.argv[1:])
suite.mkdir(exist_ok=True)
manifest = []
callback = "std::rc::Rc::new(move |x:bool,y:bool| x && !y) as std::rc::Rc<dyn Fn(bool,bool)->bool>"

def cases(package, module, export=1, **entries):
    for stage in ["s1", "s2"]:
        name = f"{package}_Test_export{export}_{stage}"
        dest = suite / name
        shutil.copytree(corpus / name / "src", dest, dirs_exist_ok=True)
        manifest.append(name)
        with (dest / "lib.rs").open("a") as file:
            for key, code in entries.items():
                body = code.replace("M::", module + "::").replace("CALLBACK", callback)
                print(f"\npub fn check_{key}() -> bool {{ {body} }}", file=file)
        (dest / "names").write_text("".join(f"check_{k}\n" for k in entries))

cases("Phantom", "Phantom_Test",
      marker="M::marker_seen(M::mk_marker::<bool>())",
      parameter="M::get_partial(M::mk_partial::<bool,bool>(false))")
cases("Constructor_Inference", "ConstructorInference",
      vacant="M::concrete_vacant()",
      partial="M::partially_witnessed(M::Itself::Type(std::marker::PhantomData::<bool>), true)")
cases("Constructors", "Constructors_Test",
      left="M::is_ok(M::Result::<bool,bool>::Ok(false))",
      swap="M::is_err(M::swap_result(M::Result::<bool,bool>::Ok(true)))")
cases("Recursive_Phantom","Recursive_Phantom_Test",
      recursive="M::is_empty_phantom(M::singleton_phantom::<bool,bool>(true))",
      nested="M::is_tip_phantom(M::nested_phantom::<bool>())")
cases("Dispatch","Dispatch_Test",
      associated="match M::base_bw() { Arith::Nat::ZeroNat=>true, _=>false }",
      trait="match M::dbl(M::Nat::Zero) { M::Nat::Zero=>true, _=>false }")
cases("Identity_Import","Plain",
      imported="M::plain_pair(true).0", local="Local::local_pair(true).0",
      shadow="M::shadow_pair(true).1", other="Consumer::imported_pair(true).1")
cases("Registered_Result","RegisteredResult",
      call="M::syntax_plain_call(true)",
      function="match M::syntax_plain_value() { M::Option::Some(f)=> f(false) && !f(true), _=>false }")
cases("Runtime_Box_Name","RuntimeBoxName",
      standard="M::inspect(M::pack(true,false)).1",
      user="M::unpack(M::Box::UserBox(true))")
cases("Mapped_Type_Import","Runtime",
      inherent="let _p = Consumer::imported_pair(true); let _l = Plain::plain(false); true")
cases("Highorder_Func","Highorder_Func_Test",
      twice="let f=M::hof2(true,CALLBACK); let g=f.clone(); f(false) && !g(true) && f(false)",
      fold="let f=M::fold(CALLBACK,List::List::Cons(true,Box::new(List::List::Nil))); f(false) && !f(true)")
cases("Nested_Equality_Instance","NestedEqualityInstance",
      different="M::compare_bool_terms(M::EqualityTerm::EVar(true),M::EqualityTerm::EVar(false))",
      same="let t=M::EqualityTerm::EFun(true,Box::new(M::List::Cons(M::EqualityTerm::EVar(false), Box::new(M::List::Nil)))); M::compare_bool_terms(t.clone(),t)")
cases("MutLastUse","MutLastUse_Test",
      borrowed="match M::lu_flip(M::lu_wrap(M::LuTree::LULeaf(false))) { M::LuTree::LUNode(_,r)=> match *r { M::LuTree::LULeaf(b)=>b, _=>false }, _=>false }")
cases("MutChains","MutChains_Test",
      copy="let x=M::MutWrap::MutWrap(true); let (y,z)=M::wrap_chain_then_dup(x); let M::MutWrap::MutWrap(b)=y; let M::MutWrap::MutWrap(c)=z; b && c")
cases("Contextual_Phantom_Shape","ContextualPhantomShape",
      pattern="M::observe_marker_pattern(CALLBACK)", payload="M::observe_marker_payload(CALLBACK,true,false)",
      context="M::observe_contextual_marker(CALLBACK)", chain="M::observe_contextual_chain(CALLBACK)")
cases("Mapped_Declaration_Shape","MappedDeclarationShape",
      duplicate="M::observe_plain_dup(CALLBACK)", local="M::observe_declaration_dup(CALLBACK)",
      empty="M::observe_declaration_empty(CALLBACK)")
cases("Existing_Container_Conversion","ExistingContainerConversion",
      apply="match M::observe_roundtrip(M::List::Cons(CALLBACK,Box::new(M::List::Nil)),true,false) { M::List::Cons(v,_)=>v, _=>false }",
      generic="let xs=M::List::Cons(CALLBACK,Box::new(M::List::Nil)); M::equal_polymorphic_callbacks(xs.clone(),xs)",
      unequal="let xs=M::List::Cons(CALLBACK,Box::new(M::List::Nil)); M::equal_callback_lists(xs,M::List::Nil)")
cases("Abort_Protocol","AbortProtocol",
      safe="M::abort_bool(M::Literal::ZeroLiteral,true)",
      empty="M::abort_bool(M::Literal::ZeroLiteral,false)",
      payload="M::abort_operand(M::abort_message(),false)",
      partial="match M::abort_partial(M::abort_message()) { M::Option::Some(f)=>f(std::rc::Rc::new(move |_:M::Unit| true)), _=>false }")
for export, module in enumerate(["CompoundBoundsProbe", "CompoundBoundsWithEvidence",
                                 "CompoundBoundsResidual"], start=1):
    cases("Compound_Call_Bounds", module, export=export,
          compound="M::poly_mark(M::BoxVal::BoxVal(true))")
cases("Method_Eta_Hygiene", "MethodNormalizeProbe",
      retain="let M::Wrap::Wrap(b) = M::run_hygiene(false); !b")
cases("Name_Hygiene", "Name_Hygiene",
      **{n: f"M::check_{n}()" for n in ("direct_parameters", "character_parameters", "eta_parameters",
                                        "pending_box_fields", "boxed_boolean_patterns", "existing_scope_controls")})
(suite/"manifest").write_text("".join(f"{name}\n" for name in manifest))
