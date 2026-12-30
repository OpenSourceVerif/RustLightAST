"""Describe ground Rust layouts from checked signatures and observed namespace data."""

import hashlib
import json
import re
from collections import defaultdict
from pathlib import Path

from inventory import lines, read, require
from signatures import HERE

BOX = "::std::boxed::Box"
WRAPPERS = {
    "Rust_Source_BigInt::Nat": ("Nat", "BigInt"),
    "Rust_Source_BigInt::Integer": ("Integer", "BigInt"),
    "Rust_Source_BigInt::Int": ("Int", "Rust_Source_BigInt::Integer"),
    "Rust_Numbers::Int": ("Int", "i128"),
}


def parts(s):
    if not s:
        return []
    depth = start = 0
    args = []
    for pos, ch in enumerate(s):
        if ch in "<(":
            depth += 1
        if ch in ">)":
            depth -= 1
        if depth == 0 and ch == ",":
            args.append(s[start:pos].strip())
            start = pos + 1
        require(depth >= 0, s)
    require(depth == 0, s)
    return args + [s[start:].strip()]


def split_ty(ty):
    if ty.startswith("(") and ty.endswith(")"):
        return "tuple", parts(ty[1:-1])
    n, sep, s = ty.partition("<")
    if not sep:
        return n, []
    require(s.endswith(">"), ty)
    return n, parts(s[:-1])


def graph(types, variants, trace):
    # The two sides must agree on every constructor, including nullary ones.
    owners, ctors = {}, defaultdict(list)
    for kind, c, path, k in lines(trace):
        p = path.replace(".", "::")
        if kind == "type":
            owners[p] = c
        if k == "constructor":
            ctors[p].append(c)
    stack = list(types)
    seen = set()
    while stack:
        ty = stack.pop()
        if ty in seen:
            continue
        seen.add(ty)
        require(len(seen) < 2000, "non-regular recursive type")
        if (
            "dyn " in ty
            or "->" in ty
            or "Rc<" in ty
            or "PhantomData<" in ty
            or "&" in ty
            or ty == "?"
        ):
            yield [ty, "unsupported", "", "", ""]
            continue
        name, args = split_ty(ty)
        if ty in ["bool", "()", "u128", "i128"]:
            yield [ty, "scalar", "", "", ""]
        elif name == BOX or name == "tuple":
            yield [ty, "box" if name == BOX else "tuple", "", "", "", *args]
            stack.extend(args)
        elif ty in WRAPPERS:
            tag, payload = WRAPPERS[ty]
            nested = payload not in WRAPPERS or variants.get(payload) == [
                [WRAPPERS[payload][0], "", "positional", WRAPPERS[payload][1]]
            ]
            if nested and variants.get(ty) == [[tag, "", "positional", payload]]:
                yield [ty, "numeric", ty, tag, ""]
            else:
                yield [ty, "layout", "", "", ""]
        elif name in variants and name in owners:
            for tag, vs, form, *fields in variants[name]:
                params = parts(vs)
                cs = set(ctors[name.rpartition("::")[0] + "::" + tag])
                if len(params) != len(args) or form != "positional" or len(cs) != 1:
                    yield [ty, "layout", name, tag, ""]
                    continue
                sub = dict(zip(params, args))

                def subst(m):
                    return sub.get(m[0], m[0])

                resolved = [
                    re.sub(r"(?<!:)\b[A-Za-z_][A-Za-z0-9_]*\b(?!:)", subst, t) for t in fields
                ]
                yield [ty, owners[name], name, tag, cs.pop(), *resolved]
                stack.extend(resolved)
        else:
            yield [ty, "unmapped", "", "", ""]


def tool_lock():
    names = ["P4_Contract.thy", "P4_Goals.thy", "goals.ML", "plan.py"]
    return "".join(f"{hashlib.sha256((HERE / n).read_bytes()).hexdigest()}  {n}\n" for n in names)


def setup(release, links, targets, named, hol, base, only):
    variants = defaultdict(lambda: defaultdict(list))
    for key, owner, *fields in lines(targets / "variants.tsv"):
        variants[key][owner].append(fields)
    paths = {
        (r["record"], r["stage"]): r["package"]
        for r in read(release / "primary/ledger/packages.tsv")
    }
    rows = defaultdict(list)
    for r in read(links / "raw.tsv"):
        if r["adapter"] != "original" and (not only or r["record"] in only):
            rows[r["record"]].append(r)
    jobs = []
    for i, rs in rows.items():
        m = json.loads((release / "primary/manifests" / (i + ".json")).read_text())
        if not any(r["link"] == "linked" for r in rs):
            continue
        is_hol = "context" in m
        trace = next(hol.glob("*/" + i + ".symbols")) if is_hol else named / i / "symbols.tsv"
        d = base / i
        d.mkdir()

        def save(f, items):
            (d / f).write_text("".join("\t".join(r) + "\n" for r in items))

        # One source context for both stages, no fallback to a similarly named theory.
        save(
            "context.tsv",
            [[m["context"], "hol"]]
            if is_hol
            else [[str(Path(m["adapted"]).with_suffix("")), str(m["command"])]],
        )
        for stage in ["1", "2"]:
            batch = [r for r in rs if r["stage"] == stage and r["link"] == "linked"]
            key = next(r["key"] for r in rs if r["stage"] == stage)
            require(all(r["key"] == key for r in batch), i)
            save(stage + ".package", [[key, paths[i, stage]]])
            deps = set()
            lines_in = []
            for r in batch:
                types = json.loads(r["rust_types"])
                flag = (
                    "generic" if r["generic"] == "True" or r["formals"] or r["bounds"] else "ground"
                )
                if flag == "ground":
                    deps.update(t.removeprefix("&") for t in types)
                lines_in.append(
                    [r["ordinal"], r["constant"], r["type_sha1"], r["actual"], flag, *types]
                )
            save(stage + ".entries", lines_in)
            save(stage + ".layout", graph(sorted(deps), variants[key], trace))
        jobs.append((i, "P1Hol" if is_hol else "P4Named"))
    return jobs
