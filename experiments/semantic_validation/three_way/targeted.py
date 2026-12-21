"""Supplement the public-signature sweep with precisely typed calls.
Fixtures keep every generated declaration and record all test-side trait instances.
"""

from pathlib import Path
import shutil
import hashlib

out = Path("targeted")
suite = out / "suite"
suite.mkdir(parents=True)
cases = []


def sample(project, module, items, setup=""):
    kind = "bool_impl" if setup else "generated"
    for st in ("stage1", "stage2"):
        crate = project + "_" + st
        d = suite / ("typed_" + crate)
        shutil.copytree(Path("allpairs", crate, "src"), d)
        names = []
        with (d / "lib.rs").open("a") as f:
            print("\n" + setup.replace("M::", module + "::"), file=f)
            for i, (op, expr) in enumerate(items):
                key = f"case_{i:02}_{op}"
                expr = expr.replace("M::", module + "::")
                print(f"pub fn {key}()->bool {{ {expr} }}", file=f)
                names.append(key)
                cases.append((d.name, key, project, st, kind, op, "bool", expr))
        (d / "names").write_text("".join(n + "\n" for n in names))


eq = "impl M::Equal for bool { fn equal(x:bool,y:bool)->bool { x==y } }\n"
phantom = "M::Itself::Type(std::marker::PhantomData)"
for project, mod, ops in [
    (
        "Shared_Container_Chain",
        "SharedContainerChain",
        ["witness_branch", "witness_chain"],
    ),
    (
        "Shared_Dictionary_Shape",
        "SharedDictionaryShape",
        ["dictionary_identity", "dictionary_forward"],
    ),
    (
        "Shared_Expected_Binding",
        "SharedExpectedBinding",
        ["witness_identity", "witness_nested", "witness_forward"],
    ),
    (
        "Shared_Self_Types",
        "SharedSelfTypes",
        ["free_witness", "self_witness_bool", "missing_self_witness_bool"],
    ),
    (
        "Shared_Shape_Substitution",
        "SharedShapeSubstitution",
        ["witness_identity", "witness_forward"],
    ),
]:
    items = []
    for op in ops:
        args = phantom if op != "witness_branch" else phantom + "," + phantom
        t = "" if op.endswith("_bool") else "::<bool>"
        items.append((op, f"match M::{op}{t}({args}) {{ M::Itself::Type(_)=>true }}"))
    sample(
        "regression_" + project + "_Test_export1",
        mod,
        items,
        eq if mod == "SharedDictionaryShape" else "",
    )

sample(
    "regression_Shared_Shape_Erasure_Test_export1",
    "SharedShapeErasure",
    [
        ("witness_branches", f"let _v=M::witness_branches::<bool>({b},()); true")
        for b in ["true", "false"]
    ]
    + [("witness_identity", "let _v=M::witness_identity::<bool>(()); true")],
)
for i, m in enumerate(["AbstractSlot", "AbstractSlotComplete"], 1):
    sample(
        "regression_Abstract_Instance_Slot_Test_export" + str(i),
        m,
        [
            (op, f"M::{op}::<bool>({phantom})")
            for op in ["slot_child_op_slot_abstract", "slot_result"]
        ],
        """impl M::SlotParent for bool { fn slot_parent_op(b:bool)->bool { b } }
impl M::SlotChild for bool { fn slot_child_op(_t:M::Itself<bool>)->bool { true } }""",
    )
for i, mod in enumerate(["ClosureBounds", "ClosureComplete", "ClosureOperational"], 1):
    setup = ""
    items = []
    for side in ["Base", "Parent", "Left", "Right"]:
        low = side.lower()
        setup += (
            f"impl M::Closure{side} for bool {{ fn closure_{low}_op(b:bool)->bool {{ "
            + ("!b" if side == "Left" else "b")
            + " } }\n"
        )
        if side == "Parent" or (i == 1 and side == "Base"):
            continue
        if i < 3:
            ops = [f"closure_{low}_op_closure_box", f"closure_{low}_result"]
        else:
            ops = [f"closure_{low}_op_closure_pair", f"closure_pair_{low}"]
        for op in ops:
            for b in ("true", "false"):
                v = (
                    f"M::ClosureBox::ClosureBox({b})"
                    if i < 3
                    else f"M::ClosurePair::ClosurePair({b},false)"
                )
                items.append((op, f"M::{op}({v})"))
    sample(
        "regression_Superclass_Closure_Bounds_Test_export" + str(i),
        mod,
        items,
        setup + (eq if i == 3 else ""),
    )

sample(
    "regression_Shared_Dictionary_Collection_Test_export1",
    "SharedDictionaryCollection",
    [
        ("eq", "M::eq(true,false)"),
        ("equal_prod", "M::equal_prod((true,false),(true,true))"),
    ]
    + [
        (op, f"M::{op}(M::DictBox::DictBox(true),M::Literal::ZeroLiteral)")
        for op in ["dispatch_dict_probe", "demand_dict_probe"]
    ],
    eq,
)
sample(
    "unit_SortBounds_Test_export1",
    "SortBounds_Test",
    [
        ("step_or_seed", f"M::step_or_seed({x},{y})")
        for x in ("true", "false")
        for y in ("true", "false")
    ]
    + [("seed_pair", f"M::seed_pair(true).{i}") for i in range(2)],
    """impl M::Seed for bool { fn seed()->bool { false } }
impl M::Tick for bool { fn tick(b:bool)->bool { !b } }""",
)
sample(
    "unit_ClassMethods_Test_export1",
    "ClassMethods_Test",
    [
        (op, "M::" + op + "(" + args + ")")
        for op, args in [
            ("inc1", "true"),
            ("choose2", "true,false"),
            ("combine3", "true,false,true"),
            ("twoop_chain", "true,false,false"),
        ]
    ],
    """impl M::Inc for bool { fn inc(x:bool)->bool { !x } }
impl M::Twoop for bool { fn op1(x:bool,y:bool)->bool { x && y } fn op2(x:bool,y:bool)->bool { x || y } }
impl M::Chooser for bool { fn pick_method(b:bool,x:bool,y:bool)->bool { if b {x} else {y} } }
impl M::Combine for bool { fn combine(x:bool,y:bool)->bool { x==y } }""",
)
sample(
    "unit_ReturnPolymorphism_Test_export1",
    "ReturnPolymorphism_Test",
    [
        (
            "conv",
            "M::conv::<bool>("
            + "Arith::Nat::Suc(Box::new(" * i
            + "Arith::Nat::ZeroNat"
            + "))" * i
            + ")",
        )
        for i in range(4)
    ],
    """impl M::PseudoNum for bool { fn pn_zero()->bool { false } fn pn_one()->bool { true }
fn pn_add(x:bool,y:bool)->bool { x!=y } }""",
)

arg = "(M::ManyChoices,std::rc::Rc<dyn Fn(Product_Type::Unit)->Code_Evaluation::Term>)"
callback = f"std::rc::Rc::new(move |_a:{arg}| {{ Option::Option::None }})"
sample(
    "regression_Shared_Case_Constraints_Test_export1",
    "Shared_Case_Constraints_Test",
    [
        (
            "full_exhaustive_many_choices",
            f"match M::full_exhaustive_many_choices({callback},Arith::{n}_natural()) {{ Option::Option::None=>true, _=>false }}",
        )
        for n in ["zero", "one"]
    ],
)
(suite / "manifest").write_text(
    "".join(d + "\n" for d in sorted({r[0] for r in cases}))
)
(suite / "inputs.sha256").write_text(
    "".join(
        f"{hashlib.sha256(f.read_bytes()).hexdigest()}  {f.relative_to(suite)}\n"
        for f in sorted(suite.rglob("*.rs"))
    )
)
(out / "cases.tsv").write_text(
    "crate\tentry\tmodule\tstage\tgroup\toperation\ttype\tbody\n"
    + "".join("\t".join(r) + "\n" for r in cases)
)
