import hashlib
import re
import shutil
import sys
from pathlib import Path

from grid import signed_boundaries

here = Path(__file__).resolve().parent
fixtures = here / "fixtures"
out = Path(sys.argv[1]).resolve()
out.mkdir(exist_ok=True, parents=True)
cases = []


def add(name, src, path=None):
    dest = out / name
    dest.mkdir(exist_ok=True)
    target = dest / "lib.rs"
    if path:
        for f in (path / "src").glob("*.rs"):
            shutil.copyfile(f, dest / f.name)
        src = target.read_text() + "\n" + src
    target.write_text(src + "\n")
    names = re.findall(r"^pub fn (case_\w+)\(\)", target.read_text(), re.M)
    assert names and len(set(names)) == len(names)
    (dest / "names").write_text("\n".join(names) + "\n")
    cases.append(name)


def wrap(d):
    return "".join(f"pub fn case_{k}()->{v[0]}{{ {v[1]} }}\n" for k, v in d.items())


def boolean(d):
    return wrap({k: ("bool", v) for k, v in d.items()})


add("old", (here.parent / "differential/evaluation/cases.rs").read_text())
add("grid", signed_boundaries())
for n in ["scope_cases", "core", "data", "flow", "ownership", "specialization"]:
    add(n, (fixtures / (n + ".rs")).read_text())
for n in ["original", "fixed"]:
    text = (fixtures / (n + ".rs")).read_text()
    add(
        n,
        text
        + "\n"
        + boolean(
            {
                "nat": "nat_check(Nat::ZeroNata)",
                "suc": "nat_check(Nat::Suc(Box::new(Nat::ZeroNata)))",
                "weak": "weak_check(Collapsed::Only)",
            }
        ),
    )
    add(
        n + "_collapsed",
        text
        + "\n"
        + boolean({"collision": "no_collision::<Collapsed>(Collapsed::Only)"}),
    )
add(
    "pair_impl",
    (fixtures / "pair_impl.rs").read_text()
    + """
impl Equal for bool {fn equal(a:bool,b:bool)->bool{a==b}}
"""
    + boolean(
        {
            "pair_true": "eq((true,false),(true,false))",
            "pair_false": "eq((true,false),(false,true))",
        }
    ),
)
for n in ["fun_s1", "fun_s2"]:
    add(
        n,
        (fixtures / (n + ".rs")).read_text()
        + """
pub fn case_id() -> bool { id(false) }
pub fn case_composition() -> u32 {
    let f=Rc::new(move |a:u32| a+1u32) as Rc<dyn Fn(u32)->u32>;
    let g=Rc::new(move |a:u32| a*3u32) as Rc<dyn Fn(u32)->u32>;
    let h=comp(f,g);
    (*h)(4u32) + (*h)(1u32)
}
""",
    )
add(
    "hof",
    (fixtures / "hof.rs").read_text()
    + "\n"
    + boolean(
        {
            x + y: f"twice_flag({x},{y})"
            for x in ["true", "false"]
            for y in ["true", "false"]
        }
    ),
)
adapters = {
    "AVL_Set_Code_Test": """pub fn case_ht()->bool { match AVL_Set_Code_Test::ht(AVL_Set_Code_Test::empty::<bool>()) { Arith::Nat::ZeroNat=>true, _=>false } }
pub fn case_node()->bool { let a=AVL_Set_Code_Test::empty::<bool>(); let b=AVL_Set_Code_Test::node(a.clone(),true,a); match AVL_Set_Code_Test::ht(b) { Arith::Nat::Suc(_)=>true, _=>false } }
""",
    "Highorder_Func_Test": """pub fn case_hof()->bool { Fun::id(true) }
pub fn case_fold()->bool { let f=std::rc::Rc::new(move |a:bool,b:bool| a && b) as std::rc::Rc<dyn Fn(bool,bool)->bool>; let xs=List::List::Cons(false,Box::new(List::List::Nil)); (*Highorder_Func_Test::fold(f,xs))(true) }
pub fn case_f1()->bool { match Highorder_Func_Test::f1(Arith::Nat::ZeroNat) { Arith::Nat::ZeroNat=>true, _=>false } }
""",
    "Listprog_Test": """pub fn case_list()->bool { List::null(Listprog_Test::lst1()) }
pub fn case_top()->bool { Listprog_Test::top(List::List::Cons(true,Box::new(List::List::Nil))) }
pub fn case_empty()->bool { List::null(Listprog_Test::empty(List::List::Cons(false,Box::new(List::List::Nil)))) }
""",
    "Recursion_Test": """pub fn case_odd()->bool { Recursion_Test::odd(Arith::Nat::Suc(Box::new(Arith::Nat::ZeroNat))) }
pub fn case_even()->bool { Recursion_Test::even(Arith::Nat::ZeroNat) }
pub fn case_fib()->bool { Recursion_Test::gt0(Recursion_Test::fib(Arith::Nat::Suc(Box::new(Arith::Nat::ZeroNat)))) }
""",
    "Tree_Set_Test": """pub fn case_tree()->bool { match Tree_Set_Test::empty::<bool>() { Tree_Test::Tree::Leaf=>true, _=>false } }
""",
    "search_Test": """impl HOL::Equal for bool {fn equal(a:bool,b:bool)->bool {a==b}}
pub fn case_hit()->bool { match search_Test::liner_search(false,List::List::Cons(false,Box::new(List::List::Nil))) {Option::Option::Some(Arith::Nat::ZeroNat)=>true, _=>false} }
pub fn case_miss()->bool { match search_Test::liner_search(false,List::List::Cons(true,Box::new(List::List::Nil))) {Option::Option::None=>true, _=>false} }
""",
}
if len(sys.argv) > 2:
    adapters["Highorder_Func_Test"] += (fixtures / "hof_entries.rs").read_text()
    adapters["search_Test"] += (fixtures / "promoted.rs").read_text()
    generated = Path(sys.argv[2])
    for mod, src in adapters.items():
        for st in ["stage1", "stage2"]:
            name = mod + "_" + st
            add(name, src, generated / name)
(out / "manifest").write_text("\n".join(cases) + "\n")
with (out / "inputs.sha256").open("w") as sums:
    for name in cases:
        for f in sorted((out / name).glob("*.rs")):
            print(
                hashlib.sha256(f.read_bytes()).hexdigest(),
                f.relative_to(out),
                file=sums,
            )
