#!/usr/bin/env python3
"""Compare resolved bindings, namespaces and paths with rustc 1.94.

HIR exposes resolution identities without lowering patterns to accesses.
THIR supplies the selected definition of type-relative associated functions.
Comparison uses source order and bijective renaming of binder identities.
"""

from dataclasses import dataclass, field
from itertools import zip_longest
import os
import re
import tempfile
from pathlib import Path

from run_elab_diff import HERE, RUSTC, cases, formal_rows, run, rust_compiles


DEF = re.compile(r"DefId\((\d+:\d+) ~ (\w+)\[[^]]+\](?:::(.*?)\s*)?\)")
HIR_ID = re.compile(r"HirId\(DefId\((\d+:\d+) ~ .*?\)\.(\d+)\)")
SPAN = re.compile(r":(\d+):(\d+): (\d+):(\d+) \(#0\)")
SOURCE_NAME = re.compile(r"((?:r#)?\w+)#\d+,$")
IDENTITY_KINDS = {"bind": "var", "local": "var", "local_fn": "fn", "local_fn_ref": "fn"}


@dataclass
class DebugNode:
    line: str
    children: list["DebugNode"] = field(default_factory=list)

    def child(self, prefix):
        return next((item for item in self.children if item.line.startswith(prefix)), None)

    def descendants(self):
        yield self
        for child in self.children:
            yield from child.descendants()


def debug_tree(dump):
    """Rust's pretty-printer indents each record field and variant argument."""
    root = DebugNode("")
    stack = [(-1, root)]
    for line in dump.splitlines():
        if not line.strip():
            continue
        indent = len(line) - len(line.lstrip())
        while stack[-1][0] >= indent:
            stack.pop()
        node = DebugNode(line.strip())
        stack[-1][1].children.append(node)
        stack.append((indent, node))
    return root


def source_span(node):
    field = node.child("span: ") if node else None
    match = SPAN.search(field.line) if field else None
    return tuple(map(int, match.groups())) if match else None


def first_match(regex, node):
    if node:
        for item in node.descendants():
            if match := regex.search(item.line):
                return match
    return None


def pretty_path(definition):
    return re.sub(r"::\{constructor#\d+\}$", "", definition[3] or "")


def rust_resolutions(work, name):
    source = work / f"{name}.rs"
    args = [*RUSTC, "-A", "warnings", source]
    env = {**os.environ, "RUSTC_BOOTSTRAP": "1"}

    def dump(kind):
        output = run([*args, "-Z", f"unpretty={kind}"], env=env, capture_output=True).stdout
        return debug_tree(output)

    hir = dump("hir-tree")
    text_lines = source.read_text().splitlines()
    owners = {}
    for node in hir.children:
        if node.line.endswith("=> OwnerNodes {") and (definition := DEF.match(node.line)):
            owners[pretty_path(definition)] = node
    aliases = {}
    impl_types = {}
    for path, owner in owners.items():
        for node in owner.descendants():
            if node.line.startswith("kind: TyAlias("):
                if target := first_match(DEF, next((n.child("res: Def(") for n in node.descendants()
                                                   if n.line.endswith("Path {")), None)):
                    aliases[path] = pretty_path(target)
            if node.line.startswith("self_ty: Ty {") and re.search(r"\{impl#\d+\}$", path):
                shape = next((n.child("res: Def(") for n in node.descendants()
                              if n.line.endswith("Path {")), None)
                if target := first_match(DEF, shape):
                    impl_types[path] = pretty_path(target)

    fn_defs = {}
    if any(node.line == "TypeRelative(" for node in hir.descendants()):
        for node in dump("thir-tree").descendants():
            if node.line != "Expr {":
                continue
            span = source_span(node)
            ty = node.child("ty: FnDef(")
            if span and ty and (target := DEF.search(ty.line)):
                fn_defs[span] = target

    def canonical(definition):
        path = pretty_path(definition)
        prefix, sep, item = path.rpartition("::")
        if prefix in impl_types:
            prefix = impl_types[prefix]
            seen = set()
            while prefix in aliases and prefix not in seen:
                seen.add(prefix)
                prefix = aliases[prefix]
            path = prefix + sep + item
        return path

    block_functions = {}
    for node in hir.descendants():
        if node.line == "Stmt {" and (kind := node.child("kind: Item(")):
            if (definition := first_match(DEF, kind)) and (span := source_span(node)):
                symbol = re.sub(r"#\d+$", "", pretty_path(definition).rsplit("::", 1)[-1])
                block_functions[definition[1]] = (span, f"{symbol}#{definition[1]}")

    events = [(span, "local_fn", value) for span, value in block_functions.values()]
    binders = {}
    for node in hir.descendants():
        if not node.line.endswith("Pat {") or not (kind := node.child("kind: Binding(")):
            continue
        span = source_span(node)
        identity = first_match(HIR_ID, kind)
        name_match = next((m for n in kind.children if (m := SOURCE_NAME.match(n.line))), None)
        if span and identity and name_match:
            key = f"{identity[1]}.{identity[2]}"
            value = f"{name_match[1]}#{key}"
            binders[key] = value
            events.append((span, "bind", value))

    def emit_target(span, target, context, kind):
        if target[1] in block_functions:
            events.append((span, "local_fn_ref", block_functions[target[1]][1]))
            return
        # The front end represents these calls and container types directly;
        # there is no PathRef for their external target in the resolved tree.
        if not target[1].startswith("0:"):
            return
        path = canonical(target)
        line, col, end_line, end_col = span
        spelling = (text_lines[line - 1][col - 1:end_col - 1] if line == end_line else "::")
        if context == "pat":
            label = "ctor_pat"
        elif context == "ty" or kind == "kind: Struct(" or "::" in spelling:
            label = "path"
        else:
            label = "global"
        events.append((span, label, path))

    def walk(node, context=None, carrier=None, kind=None):
        if node.line.startswith("kind: Use("):
            return
        for suffix, role in (("PatExpr {", "pat"), ("Pat {", "pat"),
                             ("Expr {", "expr"), ("Ty {", "ty")):
            if node.line.endswith(suffix):
                context, carrier = role, node
                direct_kind = node.child("kind: ")
                kind = direct_kind.line if direct_kind else None
                break
        if node.line == "TypeRelative(" and context == "expr" and (span := source_span(carrier)):
            target = fn_defs.get(span)
            if not target:
                raise ValueError(f"{name}: no THIR function identity for associated path at {span}")
            emit_target(span, target, context, kind)
            return
        if context and node.line.endswith("Path {") and (span := source_span(node)):
            resolution = node.child("res: ")
            if resolution and resolution.line == "res: Local(":
                identity = first_match(HIR_ID, resolution)
                events.append((span, "local", binders[f"{identity[1]}.{identity[2]}"]))
            elif resolution and resolution.line == "res: Def(" and (target := first_match(DEF, resolution)):
                emit_target(span, target, context, kind)
        for child in node.children:
            walk(child, context, carrier, kind)

    walk(hir)
    return [(kind, value) for _, kind, value in sorted(set(events))]


def compare_rows(name, rust, formal):
    mappings = {}
    reverse = {}
    for slot, (left, right) in enumerate(zip_longest(rust, formal), 1):
        if left is not None and right is not None and left[0] == right[0]:
            kind, expected, actual = left[0], left[1], right[1]
            if kind in IDENTITY_KINDS:
                expected_name, expected_id = expected.rsplit("#", 1)
                actual_name, actual_id = actual.rsplit("#", 1)
                namespace = IDENTITY_KINDS[kind]
                key = (namespace, expected_id)
                inverse = (namespace, actual_id)
                if (expected_name == actual_name and mappings.get(key, inverse) == inverse
                        and reverse.get(inverse, key) == key):
                    mappings[key] = inverse
                    reverse[inverse] = key
                    continue
            elif expected == actual:
                continue
        return f"{name} slot {slot}: rustc={left!r}, RL={right!r}; counts {len(rust)}/{len(formal)}"
    return None


def main():
    matrix = list(cases(HERE / "resolve_cases.txt", minimum=25))
    failures = []
    both = false_accepts = records = 0
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        for name, _, _, source in matrix:
            (work / f"{name}.rs").write_text(source)
        resolved = formal_rows(work, [row[0] for row in matrix], resolve_only=True)
        for name, want_rust, want_rl, _ in matrix:
            accepted = rust_compiles(work, name)
            formal = resolved[name]
            rust_status = "ACCEPT" if accepted else "REJECT"
            rl_status = "ACCEPT" if formal is not None else "REJECT"
            if (rust_status, rl_status) != (want_rust, want_rl):
                failures.append(f"{name}: expected {want_rust}/{want_rl}, got {rust_status}/{rl_status}")
            if not accepted and formal is not None:
                false_accepts += 1
                failures.append(f"{name}: RustLight resolved a crate rustc rejected")
            if accepted and formal is not None:
                rust = rust_resolutions(work, name)
                both += 1
                records += len(rust)
                if mismatch := compare_rows(name, rust, formal):
                    failures.append(mismatch)
    for failure in failures:
        print(failure)
    print(f"{len(matrix)} cases, {both} accepted by both, {false_accepts} rustc rejects accepted by RustLight")
    print(f"{records} resolution records compared, {len(failures)} mismatches")
    raise SystemExit(bool(failures))


if __name__ == "__main__":
    main()
