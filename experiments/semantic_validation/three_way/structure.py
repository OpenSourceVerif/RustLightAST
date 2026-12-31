"""Bounded full-value observations of real Base Setup functions."""

from itertools import product
from pathlib import Path
import hashlib
import shutil

out = Path("structure")
suite = out / "suite"
suite.mkdir(parents=True)
rows = []
BITS = ("false", "true")
PAIRS = list(product(BITS, repeat=2))


def emit(name, helpers, calls):
    mod = name + "_Test"
    module = "unit_" + mod + "_export1"
    for stage in ("stage1", "stage2"):
        crate = module + "_" + stage
        for start in range(0, len(calls), 24):
            dest = suite / f"{crate}_{start:03}"
            shutil.copytree(Path("allpairs") / crate / "src", dest)
            src = (
                (dest / "lib.rs").read_text()
                + "\n"
                + helpers.replace("M::", mod + "::")
                + "\n"
            )
            keys = []
            for i, (op, ty, call) in enumerate(calls[start : start + 24], start):
                body = call.replace("M::", mod + "::")
                key = f"value_{i:03}_{op}"
                keys.append(key)
                src += f"pub fn {key}() -> {ty} {{ {body} }}\n"
                rows.append((dest.name, key, module, stage, "structure", op, ty, body))
            (dest / "lib.rs").write_text(src)
            (dest / "names").write_text("".join(k + "\n" for k in keys))


bit = "fn digit(b:bool)->u64 { if b { 1u64 } else { 0u64 } }\n"
# A leading 1 and a digit in 0..7 per node, in preorder. The high bit
# distinguishes a branch from a leaf. All inputs have <= 5 nodes.
tree = (
    bit
    + """
fn pair(p:M::FlagPair)->u64 {
    match p { M::FlagPair::Flags(x,y) => digit(x)*2u64 + digit(y) }
}
fn tree(n:u64,t:M::FlagTree)->u64 {
    match t {
        M::FlagTree::FTLeaf(p) => n*8u64 + pair(p),
        M::FlagTree::FTNode(l,p,r) => tree(tree(n*8u64 + 4u64 + pair(p),*l),*r)
    }
}
"""
)
flags = [f"M::FlagPair::Flags({a},{b})" for a, b in PAIRS]
leaves = [f"M::FlagTree::FTLeaf({p})" for p in flags]


def node(left, p, r):
    return f"M::FlagTree::FTNode(Box::new({left}),{p},Box::new({r}))"


small = [node(left, p, r) for left, p, r in product(leaves, flags, leaves)]
trees = (
    leaves
    + small
    + [node(small[-2], flags[2], leaves[1]), node(leaves[1], flags[2], small[-2])]
)
emit(
    "IntegratedTree",
    tree,
    [
        (op, "u64", f"tree(1u64,M::{op}({t}))")
        for t in trees
        for op in ("ftree_flip", "ftree_mirror", "ftree_transform_chain")
    ],
)

# 1 followed by two bits per element. A length-2 list encodes to at most 31.
# For partition, the pair of results occupies disjoint base-32 digits.
lists = (
    bit
    + """
fn seq(n:u64,xs:M::ObjectList<M::BitCell>)->u64 {
    match xs {
        M::ObjectList::OEnd => n,
        M::ObjectList::OLink(p,q) => match p {
            M::BitCell::Bits(a,b) => seq(n*4u64 + digit(a)*2u64 + digit(b), *q)
        }
    }
}
fn both(p:(M::ObjectList<M::BitCell>,M::ObjectList<M::BitCell>))->u64 {
    match p { (a,b) => seq(1u64,a)*32u64 + seq(1u64,b) }
}
"""
)
calls = []
for length in range(3):
    for content in product(PAIRS, repeat=length):
        xs = "M::ObjectList::<M::BitCell>::OEnd"
        for a, b in reversed(content):
            xs = f"M::ObjectList::OLink(M::BitCell::Bits({a},{b}),Box::new({xs}))"
        for op in ("olist_swap_bits", "olist_reverse"):
            calls.append((op, "u64", f"seq(1u64,M::{op}({xs}))"))
        calls.append(("olist_partition", "u64", f"both(M::olist_partition({xs}))"))
emit("IntegratedList", lists, calls)

# Prefix codes for values 0..7, Not=8, And=9 and If=10/11.
expr = (
    bit
    + """
fn enc(n:u64,e:M::BoolExpr)->u64 {
    match e {
        M::BoolExpr::EValue(p) => match p {
            M::LeafTag::Tag(a,b,c) => n*16u64+digit(a)*4u64+digit(b)*2u64+digit(c)
        },
        M::BoolExpr::ENot(q) => enc(n*16u64+8u64,*q),
        M::BoolExpr::EAnd(l,r) => enc(enc(n*16u64+9u64,*l),*r),
        M::BoolExpr::EIf(b,l,r) => enc(enc(n*16u64+10u64+digit(b),*l),*r)
    }
}
"""
)
calls = []
values = [
    f"M::BoolExpr::EValue(M::LeafTag::Tag({a},{b},{c}))"
    for a, b, c in product(BITS, repeat=3)
]
for i, v in enumerate(values):
    other = values[7 - i]
    neg = f"M::BoolExpr::ENot(Box::new({v}))"
    conj = f"M::BoolExpr::EAnd(Box::new({v}),Box::new({other}))"
    for x in [v, neg, conj] + [
        f"M::BoolExpr::EIf({b},Box::new({neg}),Box::new({conj}))" for b in BITS
    ]:
        for op in ("expr_flip_tags", "expr_transform_chain"):
            calls.append((op, "u64", f"enc(1u64,M::{op}({x}))"))
emit("IntegratedNestedData", expr, calls)

# All four unary Boolean functions, with both captured values read.
hof = """
use std::rc::Rc;
fn table(a:bool,b:bool)->Rc<dyn Fn(bool)->bool> {
    Rc::new(move |x:bool| if x { b } else { a })
}
"""
calls = []
fs = [f"table({a},{b})" for a, b in PAIRS]
for f, x in product(fs, BITS):
    calls.append(("apply_twice", "bool", f"M::apply_twice({f},{x})"))
    for g in fs:
        calls.append(("compose", "bool", f"M::compose({f},{g},{x})"))
        for b in BITS:
            calls.append(("choose_fun", "bool", f"M::choose_fun({b},{f},{g},{x})"))
emit("HigherOrder", hof, calls)
(out / "cases.tsv").write_text(
    "crate\tentry\tmodule\tstage\tgroup\toperation\ttype\tbody\n"
    + "".join("\t".join(r) + "\n" for r in rows)
)
(suite / "manifest").write_text(
    "".join(d.name + "\n" for d in sorted(suite.iterdir()) if d.is_dir())
)
(suite / "inputs.sha256").write_text(
    "".join(
        f"{hashlib.sha256(f.read_bytes()).hexdigest()}  {f.relative_to(suite)}\n"
        for f in sorted(suite.rglob("*.rs"))
    )
)
