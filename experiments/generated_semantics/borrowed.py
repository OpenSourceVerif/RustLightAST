"""Compare original by-value APIs with the extra borrowed APIs made by O1."""
from pathlib import Path
import shutil
import sys

corpus, suite = map(Path, sys.argv[1:])
suite.mkdir()
manifest = []
ok = "M::Result::<bool,bool>::Ok(true)"
err = "M::Result::<bool,bool>::Err(false)"
marker = "std::marker::PhantomData::<bool>"


def group(package, module, **entries):
    for stage in ("s1", "s2"):
        name = f"{package}_Test_export1_{stage}"
        manifest.append(name)
        path = suite / name
        shutil.copytree(corpus / name / "src", path)
        with (path / "lib.rs").open("a") as lib:
            for fun, (args, result) in entries.items():
                values, params = [], []
                for i, (arg, borrow) in enumerate(args):
                    values.append(f"let a{i} = {arg};")
                    prefix = "&" if borrow and stage == "s2" else ""
                    params.append(f"{prefix}a{i}")
                target = fun if stage == "s1" else fun + "_borrowed"
                call = f"M::{target}({', '.join(params)})"
                body = " ".join(values + [f"let v = {call};", result])
                print(f"\npub fn check_{fun}() -> bool {{ {body.replace('M::', module+'::')} }}", file=lib)
        (path / "names").write_text("".join(f"check_{f}\n" for f in entries))


def borrowed(*args, project="v"):
    return [(arg, True) for arg in args], project


group("Constructor_Inference", "ConstructorInference",
      partially_witnessed=([(f"M::Itself::Type({marker})", True), ("true", False)], "v"))
group("Constructors", "Constructors_Test",
      is_ok=borrowed(ok), is_err=borrowed(err),
      err_or=borrowed(ok, "true"), get_or=borrowed(err, "true"),
      swap_result=borrowed(ok, project="M::is_err(v)"),
      flatten_result=borrowed(f"M::Result::<M::Result<bool,bool>,bool>::Ok({err})",
                              project="M::is_err(v)"),
      choose_first_ok=borrowed(err, ok, project="M::is_ok(v)"))
group("OrdinaryDatatype", "OrdinaryDatatype_Test",
      swap_choice=borrowed("M::TypedChoice::<bool,bool>::PickBoth(false,true)",
                           project="match v { M::TypedChoice::PickBoth(a,b) => a && !b, _ => false }"))
group("Recursive_Phantom", "Recursive_Phantom_Test",
      is_empty_phantom=borrowed("M::singleton_phantom::<bool,bool>(true)"),
      is_end_phantom=borrowed(f"M::PhantomLeft::LEnd({marker})"),
      is_tip_phantom=borrowed("M::nested_phantom::<bool>()"))
group("Shared_Datatype_Queries", "SharedDatatypeQueries",
      witness_observe=borrowed("M::witness_make(true,false)", project="v.0 && !v.1"))
(suite / "manifest").write_text("".join(f"{d}\n" for d in manifest))
