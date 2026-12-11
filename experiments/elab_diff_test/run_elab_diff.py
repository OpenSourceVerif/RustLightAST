#!/usr/bin/env python3
"""Compare RustLight with rustc 1.94 typeck and static writability.

The matrix excludes borrowck-only rejections (moves, exclusive borrows,
lifetimes and control-flow initialization). They remain rustc checks for real
Rust programs. The evaluator can get stuck when reading a moved or empty slot.
Within this matrix every rustc rejection must be rejected by RustLight, and
all shared acceptances must agree on expression and let-binding types.
"""

from collections import defaultdict
from dataclasses import dataclass, field
from itertools import zip_longest
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
RUSTC = ["rustc", "+1.94.0", "--edition=2021", "--crate-type", "lib"]
TOKEN = re.compile(r'"(?:\\.|[^"\\])*"|\'[a-zA-Z_][a-zA-Z_0-9]*|\w+|::|->|=>|\.\.=|\S')
HEADER = re.compile(r"^=== (\w+) \| (ACCEPT|REJECT) \| (ACCEPT|REJECT)\n", re.M)


@dataclass
class Function:
    name: str
    expressions: list[str] = field(default_factory=list)
    bindings: list[tuple[str, str]] = field(default_factory=list)
    generated: bool = False


@dataclass
class Group:
    opening: str
    children: list


def run(args, **kwargs):
    return subprocess.run(args, check=True, text=True, timeout=900, **kwargs)


def cases(path=HERE / "cases.txt", minimum=40):
    data = path.read_text()
    headers = list(HEADER.finditer(data))
    names = [header[1] for header in headers]
    if len(set(names)) != len(names) or len(names) < minimum:
        raise ValueError(f"{path.name}: expected at least {minimum} distinct cases")
    for header, next_header in zip_longest(headers, headers[1:]):
        end = len(data) if next_header is None else next_header.start()
        source = data[header.end():end]
        if not source.strip() or "===" in source:
            raise ValueError(f"Malformed source for {header[1]}")
        yield header[1], header[2], header[3], source


def normal_type(ty):
    ty = re.sub(r"'(?:\w+|\{erased\})\s*", "", ty)
    ty = re.sub(r"\s*\{[^{}]*\}\s*$", "", ty)
    ty = re.sub(r"\s+", "", ty.replace("dyn Fn", "fn")).removeprefix("for<>")
    ty = re.sub(r"(?:::)?(?:\w+::)+(Box|Rc)(?=<)", r"\1", ty)
    ty = ty.replace(",std::alloc::Global>", ">")
    return ty + "->()" if ty.startswith("fn(") and "->" not in ty else ty


def formal_rows(work, names, *, resolve_only=False):
    isabelle = os.environ.get("ISABELLE", "isabelle")
    dirs = ["-d", REPO.parent / "Isabelle2Rust", "-d", REPO / "theories"]
    run([isabelle, "build", *dirs, "RustLight_Semantics"])
    run([isabelle, "export", "-n", *dirs, "-O", work, "-x",
         "*RL_Diff_Export:code/**", "RustLight_Semantics"])
    [generated] = work.rglob("rustlight_eval.ML")
    poly_dir = run([isabelle, "getenv", "-b", "ML_HOME"], capture_output=True).stdout.strip()
    (work / "names").write_text("\n".join(names))
    program = work / "program.ML"
    driver = br'''
fun contents file =
  let val stream = TextIO.openIn file
      val text = TextIO.inputAll stream
  in TextIO.closeIn stream; text end;
fun octets s = map (IntInf.fromInt o Char.ord) (String.explode s);
fun report name =
  let val out = TextIO.openOut (name ^ ".types")
      fun line s = TextIO.output (out, s ^ "\n")
  in
    (case RustLight.elab_types (octets (contents (name ^ ".rs"))) of
      NONE => line "REJECT"
    | SOME rows => (line "ACCEPT"; List.app (fn (k,t) => line (k ^ "\t" ^ t)) rows));
    TextIO.closeOut out
  end;
val _ = List.app report (String.tokens Char.isSpace (contents "names"));
'''
    if resolve_only:
        driver = driver.replace(b"RustLight.elab_types", b"RustLight.resolve_dump")
    program.write_bytes(generated.read_bytes() + b"\n" + driver)
    result = subprocess.run([Path(poly_dir) / "poly", "--script", program], cwd=work,
                            capture_output=True, text=True, timeout=900)
    if result.returncode:
        raise RuntimeError(result.stdout + result.stderr)
    return {name: read_rows(work / f"{name}.types") for name in names}


def read_rows(path):
    status, *rows = path.read_text().splitlines()
    if status == "REJECT" and not rows:
        return None
    if status != "ACCEPT":
        raise ValueError(f"Invalid export status in {path}")
    return [tuple(row.split("\t", 1)) for row in rows]


def read_formal(rows):
    if rows is None:
        return None
    functions, stack = [], []
    for kind, ty in rows:
        if kind == "fn":
            fn = Function(ty)
            functions.append(fn)
            stack.append(fn)
        elif kind == "end":
            stack.pop()
        elif kind == "expr":
            stack[-1].expressions.append(normal_type(ty))
        elif kind.startswith("let:"):
            stack[-1].bindings.append((kind[4:], normal_type(ty)))
        else:
            raise ValueError(f"Unknown export row {row!r}")
    if stack:
        raise ValueError(f"Unclosed function in {path}")
    return functions


def group_tokens(source):
    root = Group("", [])
    stack = [root]
    pairs = {")": "(", "]": "[", "}": "{"}
    for token in TOKEN.findall(source):
        if token in pairs.values():
            child = Group(token, [])
            stack[-1].children.append(child)
            stack.append(child)
        elif token in pairs:
            if stack.pop().opening != pairs[token]:
                raise ValueError(f"Unbalanced HIR token {token}")
        else:
            stack[-1].children.append(token)
    if stack != [root]:
        raise ValueError("Unclosed HIR group")
    return root.children


def render(tokens):
    close = {"(": ")", "[": "]", "{": "}"}
    return " ".join(
        item if isinstance(item, str) else item.opening + render(item.children) + close[item.opening]
        for item in tokens
    )


def typed_group(item):
    if isinstance(item, Group) and item.opening == "(" and "as" in item.children:
        index = max(i for i, token in enumerate(item.children) if token == "as")
        return item.children[:index], render(item.children[index + 1:])
    return None


def block_type(tokens):
    """Recover the type of an else block printed without its own HIR wrapper."""
    if tokens:
        tail = typed_group(tokens[-1])
        if tail:
            return normal_type(tail[1])
        for token in tokens:
            node = typed_group(token)
            if node and normal_type(node[1]) == "!":
                return "!"
    return "()"


def hir_functions(source):
    """Walk rustc's typed wrappers in preorder and keep surface expression slots."""
    root = group_tokens(source)
    functions = []

    def walk(tokens, fn=None, generated=False):
        i = 0
        derived_impl = False
        while i < len(tokens):
            item = tokens[i]
            if item == "fn":
                name = tokens[i + 1]
                i += 3  # fn, name, parameter list
                while i < len(tokens):
                    body = typed_group(tokens[i])
                    if body and isinstance(body[0][0], Group) and body[0][0].opening == "{":
                        break
                    i += 1
                else:
                    raise ValueError(f"No typed function body for {name}")
                current = Function(name, generated=generated)
                functions.append(current)
                walk(body[0][0].children, current)
            elif isinstance(item, Group):
                if item.opening == "[" and "AutomaticallyDerived" in item.children:
                    derived_impl = True
                node = typed_group(item)
                if node and fn is not None:
                    body, ty = node
                    text = render(body)
                    if text.startswith("(:: core :: panicking :: panic"):
                        # The whole macro invocation corresponds to one EPanic slot.
                        fn.expressions.append(normal_type(ty))
                    elif body and body[0] in ("return", "let"):
                        # RustLight represents return as a statement and the if-let
                        # condition as the pattern plus its scrutinee.
                        walk(body, fn)
                    else:
                        fn.expressions.append(normal_type(ty))
                        callee = typed_group(body[0]) if body else None
                        if callee and re.match(r"fn\s*\(", callee[1]):
                            instance = callee[1].split("{", 1)[-1]
                            name = "".join(render(callee[0]).split())
                            if (re.search(r"\b(?:Box|Rc)\s*::.*\bnew\b", instance)
                                    or name.split("::")[-1] == "identity" and "::" in name):
                                body = body[1:]
                        walk(body, fn)
                else:
                    if fn is not None and i > 0 and tokens[i - 1] == "else" and item.opening == "{":
                        fn.expressions.append(block_type(item.children))
                    walk(item.children, fn, generated or derived_impl)
                    if item.opening == "{":
                        derived_impl = False
            i += 1

    walk(root)
    return functions


def thir_bindings(source):
    """Typed HIR omits binding annotations, so read those from each THIR let pattern."""
    functions = defaultdict(list)
    owner = None
    pattern_indent = None
    binding_indent = None
    name = None
    waiting_for_pattern = False
    for line in source.splitlines():
        function = re.match(r"^DefId\(.*::(\w+)\):$", line)
        if function:
            owner = function[1]
            functions[owner].append([])
        stripped = line.strip()
        indent = len(line) - len(line.lstrip())
        if pattern_indent is not None and indent <= pattern_indent:
            pattern_indent = binding_indent = None
        if stripped == "kind: Let {":
            waiting_for_pattern = True
        elif waiting_for_pattern and stripped == "pattern:":
            pattern_indent = indent
            waiting_for_pattern = False
        elif pattern_indent is not None:
            if stripped == "Binding {":
                binding_indent = indent
            elif binding_indent is not None and indent == binding_indent + 4:
                if stripped.startswith("name: "):
                    name = json.loads(stripped[6:])
                elif stripped.startswith("ty: "):
                    functions[owner][-1].append((name, normal_type(stripped[4:])))
                    binding_indent = None
    return functions


def rust_compiles(work, name):
    args = [*RUSTC, "-A", "warnings", work / f"{name}.rs"]
    compiled = subprocess.run([*args, "-o", work / f"{name}.rlib"],
                              text=True, capture_output=True, timeout=60)
    if compiled.returncode and (compiled.returncode != 1 or "error" not in compiled.stderr):
        raise RuntimeError(compiled.stderr or f"rustc exited {compiled.returncode}")
    return compiled.returncode == 0


def rust_types(work, name):
    args = [*RUSTC, "-A", "warnings", work / f"{name}.rs"]
    env = {**os.environ, "RUSTC_BOOTSTRAP": "1"}
    hir = run([*args, "-Z", "unpretty=hir,typed"], env=env, capture_output=True).stdout
    thir = run([*args, "-Z", "unpretty=thir-tree"], env=env, capture_output=True).stdout
    functions = hir_functions(hir)
    bindings = thir_bindings(thir)
    for fn in functions:
        fn.bindings = bindings[fn.name].pop(0)
    return [fn for fn in functions if not fn.generated]


def compare(name, rust, formal):
    if [f.name for f in rust] != [f.name for f in formal]:
        return [f"{name}: function order rustc={[f.name for f in rust]}, RL={[f.name for f in formal]}"]
    problems = []
    for a, b in zip(rust, formal):
        for kind, lhs, rhs in (("expr", a.expressions, b.expressions), ("let", a.bindings, b.bindings)):
            for i, (x, y) in enumerate(zip_longest(lhs, rhs), 1):
                if x != y:
                    problems.append(f"{name}/{a.name} {kind} #{i}: rustc={x}, RL={y}")
    return problems


def main():
    matrix = list(cases())
    mismatches = []
    both = false_accepts = expressions = bindings = 0
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        for name, _, _, source in matrix:
            (work / f"{name}.rs").write_text(source)
        formal_results_by_case = formal_rows(work, [row[0] for row in matrix])
        for name, want_rust, want_rl, _ in matrix:
            accepted = rust_compiles(work, name)
            formal = read_formal(formal_results_by_case[name])
            rust_status = "ACCEPT" if accepted else "REJECT"
            rl_status = "ACCEPT" if formal is not None else "REJECT"
            if (rust_status, rl_status) != (want_rust, want_rl):
                mismatches.append(f"{name}: expected {want_rust}/{want_rl}, got {rust_status}/{rl_status}")
            if not accepted and formal is not None:
                false_accepts += 1
                mismatches.append(f"{name}: rustc rejected a crate that RustLight accepted")
            if accepted and formal is not None:
                rust = rust_types(work, name)
                both += 1
                expressions += sum(len(fn.expressions) for fn in rust)
                bindings += sum(len(fn.bindings) for fn in rust)
                mismatches.extend(compare(name, rust, formal))
    for mismatch in mismatches:
        print(mismatch)
    print(f"{len(matrix)} cases, {both} accepted by both, {false_accepts} rustc rejects accepted by RustLight")
    print(f"{expressions} expression slots and {bindings} let bindings compared, {len(mismatches)} mismatches")
    raise SystemExit(bool(mismatches))


if __name__ == "__main__":
    main()
