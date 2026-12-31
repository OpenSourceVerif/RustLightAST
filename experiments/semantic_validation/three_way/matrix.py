"""Generate paired, closed observations over unmodified Isabelle2Rust modules."""

import hashlib
import itertools as it
from pathlib import Path
import shutil
import sys

inputs, out = map(Path, sys.argv[1:3])
out.mkdir(parents=True, exist_ok=False)
suite = out / "suite"
suite.mkdir()
manifest, rows, hashes = [], [], []
bits = ("false", "true")


def nat(n):
    return "Arith::Nat::Suc(Box::new(" * n + "Arith::Nat::ZeroNat" + "))" * n


def ls(items):
    return (
        "".join("List::List::Cons(" + v + ",Box::new(" for v in items)
        + "List::List::<bool>::Nil"
        + "))" * len(items)
    )


def words(n):
    return (x for m in range(n + 1) for x in it.product(bits, repeat=m))


def observation(name, expr, ty="bool"):
    cases.append((name, expr, ty))


def number(name, expr):
    observation(name, f"obs_nat({expr})", "u32")


def sequence(name, expr):
    observation(name, f"obs_seq({expr})", "u32")


# These observers convert only the final value. They neither call the model
# nor supply an expected answer. A leading one distinguishes list lengths.
count = """fn obs_nat(n:Arith::Nat)->u32 {
    match n { Arith::Nat::ZeroNat => 0u32, Arith::Nat::Suc(p) => 1u32 + obs_nat(*p) }
}
"""
seq = """fn obs_seq(xs:List::List<bool>)->u32 {
    match xs { List::List::Nil => 1u32, List::List::Cons(x,p) =>
        2u32 * obs_seq(*p) + (if x { 1u32 } else { 0u32 }) }
}
"""
# Only the explicitly marked auxiliary instantiations use test-side impls.
boolean_impls = """impl HOL::Equal for bool {fn equal(a:bool,b:bool)->bool {a==b}}
impl Orderings::Ord for bool {
    fn less_eq(a:bool,b:bool)->bool { !a || b }
    fn less(a:bool,b:bool)->bool { !a && b }
}
"""


def flush(module, helpers="", group="generated"):
    cases[:] = list(dict.fromkeys(cases))
    assert cases and len(set(cases)) == len(cases)
    for st in ("stage1", "stage2"):
        project = inputs / (module + "_" + st) / "src"
        assert project.is_dir(), project
        for start in range(0, len(cases), 32):
            batch = cases[start : start + 32]
            d = f"{module}_{st}_{group}_{start // 32:02}"
            dest = suite / d
            shutil.copytree(project, dest)
            manifest.append(d)
            names = []
            with (dest / "lib.rs").open("a") as lib:
                print("\n" + helpers, file=lib)
                for j, (fn, src, t) in enumerate(batch, start):
                    key = f"case_{fn}_{j:04}"
                    print(f"pub fn {key}()->{t} {{ {src} }}", file=lib)
                    names.append(key)
                    rows.append((d, key, module, st, group, fn, t, src))
            (dest / "names").write_text("\n".join(names) + "\n")
            for f in sorted(dest.rglob("*.rs")):
                hashes.append(
                    f"{hashlib.sha256(f.read_bytes()).hexdigest()}  {f.relative_to(suite)}"
                )
    cases.clear()


cases = []
if len(sys.argv) == 3:
    R = "Recursion_Test"
    for n in range(7):
        x = nat(n)
        for op in ("gt0", "odd", "even"):
            observation(op, f"{R}::{op}({x})")
        for op in ("prede", "fib", "fib2", "fib1_case", "nest"):
            number(op, f"{R}::{op}({x})")
        if n <= 3:
            for op in ("fact", "fact2"):
                number(op, f"{R}::{op}({x})")
            number("fact_help", f"{R}::fact_help({x},{nat(1)})")
    for i, j in it.product(range(4), repeat=2):
        for op in ("add", "sub", "addcase", "time", "exp", "a"):
            if op == "a" and (i > 2 or j > 2):
                continue
            if op == "exp" and i**j > 12:
                continue
            number(op, f"{R}::{op}({nat(i)},{nat(j)})")
    for w in words(3):
        observation("len2", f"{R}::len2({ls(w)})")
        for op in ("sep", "sep0", "sep0case", "sep2"):
            sequence(op, f"{R}::{op}({ls(w)},true)")
    for a, b in it.product(bits, repeat=2):
        for op in ("first", "second"):
            observation(op, f"{R}::{op}(({a},{b}))")
    flush(R, count + seq)

    L = "Listprog_Test"
    for w in words(3):
        x = ls(w)
        observation("top", f"{L}::top({x})")
        observation("pop", f"{L}::pop({x}).0")
        sequence("pop_tail", f"{L}::pop({x}).1")
        sequence("empty", f"{L}::empty({x})")
        sequence("push", f"{L}::push(true,{x})")
        sequence("rev", f"List::rev({x})")
        number("size", f"List::size_list({x})")
        for i in range(len(w) + 1):
            observation("char_at", f"{L}::char_at({x},{nat(i)})")
        sequence("substring", f"{L}::substring({x},{nat(1)},{nat(2)})")
    for i in range(1, 8):
        observation("lst" + str(i), f"List::null({L}::lst{i}())")
    for n, b in it.product(range(4), bits):
        q = f"{L}::enque({L}::initq::<bool>({nat(n)}),{b})"
        observation("enque", q + ".1")
        observation(
            "deque",
            f"match {L}::deque({q}.0).1 {{ Option::Option::Some(x)=>x, _=>false }}",
        )
    flush(L, count + seq)

    H = "Highorder_Func_Test"

    def rc(body, binary=False):
        args = "a:bool,b:bool" if binary else "a:bool"
        ty = "bool,bool" if binary else "bool"
        return f"std::rc::Rc::new(move |{args}| {{ {body} }}) as std::rc::Rc<dyn Fn({ty})->bool>"

    for w in words(3):
        x = ls(w)
        for op in ("mapa", "filter"):
            for f in ("!a", "a"):
                sequence(op, f"{H}::{op}({rc(f)},{x})")
        for op in ("fold", "foldr", "foldl"):
            for b in bits:
                f = rc("!a || b", True)
                y = (
                    f"(*{H}::{op}({f},{x}))({b})"
                    if op != "foldl"
                    else f"{H}::{op}({f},{b},{x})"
                )
                observation(op, y)
    for a, b in it.product(bits, repeat=2):
        observation("hof1", f"{H}::hof1({rc('a && !b', True)},{a},{b})")
        observation(
            "hof2",
            f"let h={H}::hof2({a},{rc('a || b', True)}); (*h)({b}) != (*h)(!{b})",
        )
        for f, g in it.product(["a", "!a", "false", "true"], repeat=2):
            observation(
                "comp",
                f"let h=Fun::comp({rc(f)},{rc(g)}); (if (*h)({a}) {{2u8}} else {{0u8}}) + (if (*h)({b}) {{1u8}} else {{0u8}})",
                "u8",
            )
    for n in range(4):
        number("f1", f"{H}::f1({nat(n)})")
        number("fof1", f"{H}::fof1({nat(n)})")
    for i in (1, 2):
        observation("l" + str(i), f"List::null({H}::l{i}())")
    for v in bits:
        observation("id", f"Fun::id({v})")
    flush(H, count + seq)

    A = "AVL_Set_Code_Test"
    for i, j in it.product(range(6), repeat=2):
        observation("eq", f"HOL::eq({nat(i)},{nat(j)})")
        observation(
            "nested_eq",
            f"HOL::eq(({nat(i)},({nat(0)},{nat(1)})),({nat(j)},({nat(0)},{nat(1)})))",
        )
        observation(
            "cmp",
            f"match Cmp_Test::cmp({nat(i)},{nat(j)}) {{Cmp_Test::CmpVal::LT=>0u8,Cmp_Test::CmpVal::EQ=>1u8,_=>2u8}}",
            "u8",
        )
    e = f"{A}::empty::<Arith::Nat>()"
    number("empty", f"{A}::ht({e})")
    for op in ("node", "ball", "balr"):
        number(op, f"{A}::ht({A}::{op}({e},{nat(1)},{e}))")
    for arr in list(it.permutations(range(3))) + [(0, 0), (1, 0), (2,)]:
        z = e
        for i in arr:
            z = f"{A}::insert({nat(i)},{z})"
        number("insert", f"{A}::ht({z})")
        number("split_max", f"{A}::split_max({z}).1")
        for i in range(3):
            number("delete", f"{A}::ht({A}::delete({nat(i)},{z}))")
    flush(A, count)

    T = "Tree_Set_Test"
    for ty in ("bool", "u8", "(bool,bool)"):
        observation(
            "empty",
            f"match {T}::empty::<{ty}>() {{ Tree_Test::Tree::Leaf=>true,_=>false }}",
        )
    flush(T)
    for w in words(2):
        z = f"{T}::empty::<bool>()"
        for v in w:
            z = f"{T}::insert({v},{z})"
        for b in bits:
            observation("isin", f"{T}::isin({z},{b})")
            for op in ("delete", "delete2"):
                observation(op, f"{T}::isin({T}::{op}({b},{z}),{b})")
        if w:
            observation("split_min", f"{T}::split_min({z}).0")
    flush(T, boolean_impls, "bool_impl")

    S = "search_Test"
    for w in words(4):
        for b in bits:
            for op in ("liner_search", "binary_search"):
                if op == "binary_search" and tuple(sorted(w)) != w:
                    continue
                observation(
                    op,
                    f"match {S}::{op}({b},{ls(w)}) {{ Option::Option::Some(n)=>1u32 + obs_nat(n), _=>0u32 }}",
                    "u32",
                )
    flush(S, count + boolean_impls, "bool_impl")

else:
    assert sys.argv[3:] == ["--extra"]
    ord_impl = boolean_impls[boolean_impls.index("impl Orderings") :]
    for module, sort in [
        ("Bubblesort_Test", "bubblesort"),
        ("Quicksort_Test", "quicksort"),
        ("InsertSort_Test", "isort"),
        ("MergeSort_Test", "msort"),
    ]:
        for w in words(3):
            sequence(sort, f"{module}::{sort}({ls(w)})")
            if sort == "bubblesort":
                sequence("bubble_min", f"{module}::bubble_min({ls(w)})")
            elif sort == "isort":
                sequence("insort", f"{module}::insort(false,{ls(w)})")
            elif sort == "msort":
                sequence("merge", f"{module}::merge({ls(sorted(w))},{ls(('true',))})")
        flush(module, seq + ord_impl, "bool_impl")
    for w in words(2):
        for v in bits:
            for op in ["ins_list", "del_list"]:
                sequence(op, f"List_Ins_Del_Test::{op}({v},{ls(sorted(w))})")
    flush("List_Ins_Del_Test", seq + boolean_impls, "bool_impl")
    for a, b in it.product(bits, repeat=2):
        observation(
            "cmp",
            f"match Cmp_Test::cmp({a},{b}) {{ Cmp_Test::CmpVal::LT=>0u8, Cmp_Test::CmpVal::EQ=>1u8, Cmp_Test::CmpVal::GT=>2u8 }}",
            "u8",
        )
    flush("Cmp_Test", boolean_impls, "bool_impl")
    leaf = "Tree_Test::Tree::<(bool,bool)>::Leaf"
    for v in bits:
        observation("isin", f"Isin2_Test::isin({leaf},{v})")
        for x in bits:
            observation(
                "isin",
                f"Isin2_Test::isin(Tree_Test::Tree::Node(Box::new({leaf}),({x},true),Box::new({leaf})),{v})",
            )
    flush("Isin2_Test", boolean_impls, "bool_impl")
    pq = "PriorityQueue_Test"
    for w in words(2):
        q = pq + "::empty::<bool,bool>()"
        for i, v in enumerate(w):
            q = f"{pq}::push({bits[i]},{v},{q})"
        for op in ["is_empty", "min"]:
            observation(op, f"{pq}::{op}({q})")
        for op in ["values", "priorities"]:
            sequence(op, f"{pq}::{op}({q})")
        observation(
            "pop",
            f"match {pq}::pop({q}) {{ Option::Option::None=>0u8, Option::Option::Some(_)=>1u8 }}",
            "u8",
        )
        if w:
            observation("remove_min", f"{pq}::is_empty({pq}::remove_min({q}))")
    flush(pq, seq + boolean_impls, "bool_impl")

(suite / "manifest").write_text("\n".join(manifest) + "\n")
(suite / "inputs.sha256").write_text("\n".join(hashes) + "\n")
(out / "cases.tsv").write_text(
    "crate\tentry\tmodule\tstage\tgroup\toperation\ttype\tbody\n"
    + "".join("\t".join(r) + "\n" for r in rows)
)
print("batches", len(manifest), "observations", len(rows))
