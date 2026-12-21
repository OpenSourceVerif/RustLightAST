"""Synthesize shared calls from Stage 1 signatures; preflight both Rust wrappers."""

import re
import shutil
import subprocess
import hashlib
import concurrent.futures
from pathlib import Path

root = Path("allpairs")
out = Path("broad")
suite = out / "suite"
suite.mkdir(parents=True)
tmp = out / "preflight"
tmp.mkdir()


# Delimiters in type strings. Protect Rust's -> inside Fn while splitting.
def split(s):
    out = []
    dep = 0
    start = 0
    for i, c in enumerate(s.replace("->", "=>")):
        if c in "(<[":
            dep += 1
        if c in ")]" or (c == ">" and s[i - 1] != "-"):
            dep -= 1
        if not dep and c == ",":
            out.append(s[start:i].strip())
            start = i + 1
    if s[start:].strip():
        out.append(s[start:].strip())
    return out


def atom(t):
    v = t.strip()
    if v.startswith("(") and v.endswith(")"):
        return "tuple", split(v[1:-1])
    return (
        v.split("<")[0].strip().split("::")[-1],
        split(v[v.index("<") + 1 : -1]) if "<" in v else [],
    )


def subst(s, types):
    return re.sub(r"\b\w+\b", lambda m: types.get(m[0], m[0]), s)


def path(t, enums):
    n, ps = atom(t)
    if n == "tuple":
        return "(" + ",".join(path(p, enums) for p in ps) + ")"
    return (
        (enums[n][0] + "::" if n in enums else "std::rc::" if n == "Rc" else "")
        + n
        + ("<" + ",".join(path(p, enums) for p in ps) + ">" if ps else "")
    )


def infer(ty, env, seed, depth=0):
    if depth > 5:
        raise ValueError("depth")
    n, ps = atom(ty)
    if n == "bool":
        return "true" if seed % 2 else "false"
    if n in ("i8", "i32", "u8", "u32", "usize"):
        return str(seed % 2) + n
    if n == "tuple":
        return (
            "("
            + ",".join(infer(p, env, seed + j, depth + 1) for j, p in enumerate(ps))
            + ")"
        )
    if n == "Box":
        return "Box::new(" + infer(ps[0], env, seed, depth + 1) + ")"
    if n == "Rc" and ps and "dyn Fn" in ps[0]:
        a = re.fullmatch(r"dyn Fn\s*\((.*)\)\s*->\s*(.*)", ps[0])
        if not a:
            raise ValueError("dyn")
        xs, ret = split(a[1]), a[2].strip()
        args = [f"v{i}:" + path(p, env) for i, p in enumerate(xs)]
        code = next((f"v{i}" for i, p in enumerate(xs) if p == ret), None)
        if code is None:
            code = infer(ret, env, seed, depth + 1)
        if ret == "bool" and seed % 2:
            code = "!(" + code + ")"
        types = ",".join(path(p, env) for p in xs)
        return (
            "std::rc::Rc::new(move |"
            + ",".join(args)
            + "| {"
            + code
            + "}) as std::rc::Rc<dyn Fn("
            + types
            + ")->"
            + path(ret, env)
            + ">"
        )
    mod, params, choices = env[n]
    mapping = dict(zip(params, ps))
    variants = sorted(choices, key=lambda p: len(p[1]))
    ix = (seed % min(3, len(variants))) if depth < 2 else 0
    for key, fields in variants[ix:] + variants[:ix]:
        if len(fields) > 8:
            continue
        try:
            args = [infer(subst(t, mapping), env, seed, depth + 1) for t in fields]
            return (
                mod
                + "::"
                + n
                + "::"
                + key
                + ("(" + ",".join(args) + ")" if args else "")
            )
        except (ValueError, KeyError, IndexError):
            continue
    raise ValueError("no constructor")


def result(t, expr, env, seed):
    n, ps = atom(t)
    if n in ("bool", "u8", "u32", "i32", "i8", "usize"):
        return t, expr, "scalar"
    if n == "tuple" and ps:
        ty, x, k = result(ps[0], "(" + expr + ").0", env, seed)
        return ty, x, "first_" + k
    if n == "Rc" and ps:
        a = re.fullmatch(r"dyn Fn\s*\((.*)\)\s*->\s*(.*)", ps[0])
        if not a:
            raise ValueError("opaque")
        args = ",".join(infer(t, env, seed) for t in split(a[1]))
        ty, body, k = result(a[2].strip(), "(*(" + expr + "))(" + args + ")", env, seed)
        return ty, body, "apply_" + k
    mod, params, cons = env[n]
    if not cons or len(cons) > 24:
        raise ValueError("output")
    # Distinguish full small Peano results (overflow is a panic, never a pass).
    if n == "Nat" and {v for v, fs in cons} == {"ZeroNat", "Suc"}:
        return "u32", "rl45_nat(" + expr + ")", "nat"
    if len(cons) == 1 and not cons[0][1]:
        return "u8", "let _value = " + expr + "; 0u8", "unit"
    arms = [
        mod
        + "::"
        + n
        + "::"
        + v
        + ("(" + ",".join("_" for _ in fields) + ")" if fields else "")
        + "=>"
        + str(i)
        + "u8"
        for i, (v, fields) in enumerate(cons)
    ]
    return "u8", "match " + expr + " {" + ",".join(arms) + "}", "tag"


def generate(project):
    src = root / (project + "_stage1") / "src"
    modules = re.findall(r"pub mod (\w+);", (src / "lib.rs").read_text())
    env = {}
    for mod in reversed(modules):
        path = src / (mod + ".rs")
        if not path.exists():
            continue
        for n, params, body in re.findall(
            r"^pub enum (\w+)\s*(?:<([^>]+)>)?\s*\{([^{}]*)\}", path.read_text(), re.M
        ):
            choices = []
            for variant in split(body):
                m = re.fullmatch(r"(\w+)\s*(?:\((.*)\))?", variant, re.S)
                if m:
                    choices.append((m[1], split(m[2] or "")))
            if choices:
                env[n] = (mod, split(params), choices)
    mod = modules[0]
    text = (src / (mod + ".rs")).read_text()
    specs = []
    skipped = []
    for f, sig in re.findall(r"^pub fn (\w+)\s*([^{]*)\{", text, re.M):
        try:
            h = sig.split("where")[0].strip()
            names = []
            if h.startswith("<"):
                names = split(h[1 : h.index(">")])
                h = h[h.index(">") + 1 :].strip()
            i = next(
                i
                for i, c in enumerate(h)
                if c == ")" and h[:i].count("(") == h[:i].count(")") + 1
            )
            args = [v.split(":", 1)[1].strip() for v in split(h[1:i])]
            ret = h[i + 1 :].strip()[2:].strip()
            if not ret:
                raise ValueError("unit")
            replacements = {a: "bool" for a in names}
            call = (
                mod
                + "::"
                + f
                + ("::<" + ",".join(replacements.values()) + ">" if names else "")
            )
            for seed in range(3 if args else 1):
                inputs = [
                    infer(subst(ty, replacements), env, seed + j)
                    for j, ty in enumerate(args)
                ]
                ty, body, kind = result(
                    subst(ret, replacements),
                    call + "(" + ",".join(inputs) + ")",
                    env,
                    seed,
                )
                if (f, ty, kind, body) not in specs:
                    specs.append((f, ty, kind, body))
        except (KeyError, IndexError, ValueError, StopIteration, RecursionError) as err:
            skipped.append(
                (project, f, "unsupported_signature", str(err).replace("\n", " "))
            )

    def rendered(specs):
        helpers = ""
        if any("rl45_nat(" in b for f, t, k, b in specs):
            name = env["Nat"][0] + "::Nat"
            helpers = f"fn rl45_nat(x:{name})->u32 {{ match x {{ {name}::ZeroNat=>0u32, {name}::Suc(p)=>1u32+rl45_nat(*p) }} }}\n"
        return (
            "\n"
            + helpers
            + "".join(
                f"pub fn case_{i:03}_{f}()->{t} {{ {body} }}\n"
                for i, (f, t, k, body) in enumerate(specs)
            )
        )

    def preflight(items):
        if not items:
            return []
        for st in ("stage1", "stage2"):
            lib = (root / (project + "_" + st) / "src/lib.rs").resolve()
            cmd = [
                "rustc",
                "--edition=2024",
                "--crate-type=lib",
                "--crate-name",
                "preflight",
                "--emit=metadata",
                "-A",
                "warnings",
                "-o",
                str((tmp / (project + ".rmeta")).resolve()),
                "-",
            ]
            proc = subprocess.run(
                cmd,
                cwd=lib.parent,
                input=lib.read_text() + rendered(items),
                text=True,
                capture_output=True,
                timeout=120,
            )
            if proc.returncode:
                if len(items) == 1:
                    why = proc.stderr.splitlines()[0].replace("\t", " ")
                    skipped.append((project, items[0][0], "adapter_" + st, why[:180]))
                    return []
                j = len(items) // 2
                return preflight(items[:j]) + preflight(items[j:])
        return items

    valid = preflight(specs)
    rows = []
    if valid:
        for st in ("stage1", "stage2"):
            d = project + "_" + st
            dest = suite / d
            shutil.copytree(root / d / "src", dest)
            with (dest / "lib.rs").open("a") as f:
                f.write(rendered(valid))
            names = []
            for i, (fn, t, kind, expr) in enumerate(valid):
                name = f"case_{i:03}_{fn}"
                names.append(name)
                rows.append((d, name, project, st, kind, fn, t, expr))
            (dest / "names").write_text("\n".join(names) + "\n")
    print(project, len(valid), len(skipped), flush=True)
    return rows, skipped


rows, skips = [], []
projects = [
    line.split("\t")[0]
    for line in (root / "pairs.tsv").read_text().splitlines()[1:]
    if line.split("\t")[2] == line.split("\t")[4] == "0"
]
with concurrent.futures.ThreadPoolExecutor(8) as pool:
    for r, s in pool.map(generate, projects):
        rows += r
        skips += s
(out / "cases.tsv").write_text(
    "crate\tentry\tmodule\tstage\tgroup\toperation\ttype\tbody\n"
    + "".join("\t".join(r) + "\n" for r in rows)
)
(out / "skipped.tsv").write_text(
    "module\tfunction\tcategory\treason\n" + "".join("\t".join(r) + "\n" for r in skips)
)
(suite / "manifest").write_text(
    "".join(d + "\n" for d in sorted(set(r[0] for r in rows)))
)
(suite / "inputs.sha256").write_text(
    "".join(
        f"{hashlib.sha256(f.read_bytes()).hexdigest()}  {f.relative_to(suite)}\n"
        for f in sorted(suite.rglob("*.rs"))
    )
)
print(len(rows), len(skips))
