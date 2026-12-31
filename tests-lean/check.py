#!/usr/bin/env python3
"""Compare the Lean semantics with rustc.

    python3 tests-lean/check.py

builds `rustlight` and `rltest` (`theories-lean`), and checks that

* every `case_*` function of the Rust sources below has the same outcome in Lean:
  the same value, or a panic with the same message; except the ones in REFUSED,
  which the frontend does not take;
* the resolver and the elaborator accept and reject the crates of
  `experiments/differential/elaboration` as RustLight should;
* every program of `rust/invalid.rs` is rejected by rustc, with the error it
  names, and in Lean it is refused, or found out when it runs;
* what is printed for a source is read again as the same tree;
* every line of the table of integer operators is what rustc computes.

rustc runs with overflow checks, as in a debug build. `random_test.py` compares
random programs, and `coverage.py` the features of the coverage table.
"""
from __future__ import annotations

import concurrent.futures
import pathlib
import re
import subprocess
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent
LEAN = ROOT / 'theories-lean'
CRATES = ROOT / 'experiments/differential/elaboration'
FIXTURES = ROOT / 'experiments/semantic_validation/fixtures'
# suite: (Rust source, whether it must be the root of the crate)
SOURCES = {
    'diff_test': (ROOT / 'experiments/differential/evaluation/cases.rs', True),
    **{name: (FIXTURES / f'{name}.rs', False) for name in ('core', 'data', 'flow', 'scope_cases', 'ownership')},
    'extra': (HERE / 'rust/extra.rs', False),
    'frontend': (HERE / 'rust/frontend.rs', False),
}
# Functions of extra.rs that the frontend refuses.
REFUSED = {'case_string_pattern'}
RUSTC = ['rustc', '+1.94.0', '--edition', '2024', '-C', 'overflow-checks=yes']
TYPES = 'u8 u16 u32 u64 u128 usize i8 i16 i32 i64 i128 isize'.split()

SHOW = 'trait Show { fn show(self) -> String; }\n' + ''.join(
    f'impl Show for {t} {{ fn show(self) -> String {{ format!("{t} {{self}}") }} }}\n' for t in TYPES + ['bool'])

# Runs a function, and gives its value or the message of its panic.
OUTCOME = '''
std::thread_local! { static MESSAGE: std::cell::RefCell<String> = Default::default(); }
fn hook() {
    std::panic::set_hook(Box::new(|info| {
        let text = info.payload_as_str().unwrap_or("?").to_string();
        MESSAGE.with(|m| *m.borrow_mut() = text);
    }));
}
fn outcome<T: Show>(f: impl FnOnce() -> T) -> String {
    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)) {
        Ok(v) => v.show(),
        Err(_) => MESSAGE.with(|m| format!("panic {}", m.borrow())),
    }
}
'''


def run(command, **options):
    done = subprocess.run(command, text=True, capture_output=True, **options)
    if done.returncode:
        sys.exit(f'{" ".join(map(str, command))}\n{done.stdout}{done.stderr}')
    return done.stdout


def rust(directory, name, text, stdin=None):
    """Compile and run a Rust program."""
    source = directory / f'{name}.rs'
    source.write_text(text)
    run([*RUSTC, '--cap-lints', 'allow', '-o', directory / name, source])
    return run([directory / name], input=stdin)


def cases_program():
    """The outcomes of all `case_*` functions."""
    parts, calls = [SHOW, OUTCOME], []
    for suite, (path, root) in SOURCES.items():
        text = path.read_text()
        include = f'include!("{path}");'
        parts.append(include if root else f'mod {suite} {{ {include} }}')
        for case in re.findall(r'\bfn (case_\w+)\(\)', text):
            calls.append(f'println!("{suite}\\t{case}\\t{{}}", outcome({"crate" if root else suite}::{case}));')
    return '\n'.join([*parts, 'fn main() {', 'hook();', *calls, '}'])


def integers_program():
    """Reads the table Lean prints, and prints it with the results of rustc."""
    binary = '+ - * / % & | ^'.split()
    compare = '== != < > <= >='.split()
    parse = '.parse().unwrap()'
    arms = []
    for t in TYPES:
        for ops in (binary, compare):
            arms += [f'("{op}", "{t}", "{t}") => {{ let (a, b): ({t}, {t}) = (x{parse}, y{parse}); outcome(move || a {op} b) }}'
                     for op in ops]
        arms += [f'("{op}", "{t}", "{u}") => {{ let (a, b): ({t}, {u}) = (x{parse}, y{parse}); outcome(move || a {op} b) }}'
                 for u in TYPES for op in ('<<', '>>')]
        unary = {'!': '!a', **({'neg': '-a'} if t[0] == 'i' else {}), **{f'as {u}': f'a as {u}' for u in TYPES}}
        arms += [f'("{op}", "{t}", "") => {{ let a: {t} = x{parse}; outcome(move || {e}) }}' for op, e in unary.items()]
    return f'''{SHOW}{OUTCOME}
fn main() {{
    hook();
    for line in std::io::stdin().lines() {{
        let line = line.unwrap();
        let parts: Vec<&str> = line.split('\\t').collect();
        let (t, x) = parts[2].split_once(' ').unwrap();
        let (u, y) = if parts.len() == 5 {{ parts[3].split_once(' ').unwrap() }} else {{ ("", "") }};
        let r = match (parts[1], t, u) {{
            {"".join(f"{arm},{chr(10)}" for arm in arms)}
            _ => panic!("no such line"),
        }};
        println!("{{}}\\t{{r}}", parts[..parts.len() - 1].join("\\t"));
    }}
}}'''


def rejected(directory):
    """The programs of `invalid.rs`: for each its name, and what is wrong if
    rustc does not give the error it should."""
    parts = re.split(r'^//# (\w+) (\w+)\n', (HERE / 'rust/invalid.rs').read_text(), flags=re.M)[1:]

    def compile_one(part):
        name, error, text = part
        source = directory / f'invalid_{name}.rs'
        source.write_text(text)
        done = subprocess.run([*RUSTC, '--emit=metadata', '--out-dir', directory, source], text=True, capture_output=True)
        found = re.findall(r'^error\[(E\d+)\]', done.stderr, flags=re.M) + re.findall(r'#\[deny\((\w+)\)\]', done.stderr)
        return name, None if done.returncode and error in found else f'rustc: expected {error}, found {found}'

    with concurrent.futures.ThreadPoolExecutor() as pool:
        return dict(pool.map(compile_one, zip(parts[::3], parts[1::3], parts[2::3])))


def main():
    run(['lake', 'build', 'rltest', 'rustlight'], cwd=LEAN)
    driver = LEAN / '.lake/build/bin/rltest'
    rustlight = LEAN / '.lake/build/bin/rustlight'
    failures = []

    def compare(what, left, right):
        """`left` and `right`: outcomes by name, the ones of rustc (or the
        verdicts RustLight should give) and the ones of Lean."""
        for key in sorted(left.keys() | right.keys()):
            if left.get(key) != right.get(key):
                failures.append(f'{what} {key}: expected {left.get(key)!r}, Lean {right.get(key)!r}')
        print(f'{what}: {len(left)} compared')

    with tempfile.TemporaryDirectory() as temporary:
        directory = pathlib.Path(temporary)

        program = cases_program()
        expected = {}
        for line in rust(directory, 'cases', program).splitlines():
            suite, name, result = line.split('\t')
            expected[suite, name] = result
        for suite, (path, _) in SOURCES.items():
            cases = {n: r for (s, n), r in expected.items() if s == suite}
            lean = dict(line.split('\t', 1) for line in run([rustlight, path, *cases]).splitlines())
            compare(suite, {n: 'refused' if n in REFUSED else r for n, r in cases.items()},
                    {n: 'refused' if r.startswith('refused') else r for n, r in lean.items()})

        for mode, name in ('elab', 'cases.txt'), ('resolve', 'resolve_cases.txt'):
            rows = [line.split('\t') for line in run([driver, mode, CRATES / name]).splitlines()]
            compare(mode, {n: e for n, e, _ in rows}, {n: f for n, _, f in rows})

        errors = rejected(directory)
        found = {}
        for name in errors:
            lines = subprocess.run([rustlight, directory / f'invalid_{name}.rs', 'main'], text=True, capture_output=True).stdout
            result = lines.strip().split('\t')[-1]
            found[name] = 'found' if re.match(r'refused|ub |stuck', result) else result
        compare('invalid', {n: e or 'found' for n, e in errors.items()}, found)

        sources = [p for d in ('coverage', 'memory', 'rust') for p in sorted((HERE / d).glob('*.rs'))]
        trips = dict(line.split('\t') for line in run([driver, 'trips', *sources]).splitlines())
        trips = {pathlib.Path(p).name: r for p, r in trips.items() if r != 'not parsed'}
        compare('print', dict.fromkeys(trips, 'same'), trips)

        table = run([driver, 'integers'])
        split = lambda text: dict(line.rsplit('\t', 1) for line in text.splitlines())
        compare('integers', split(rust(directory, 'integers', integers_program(), table)), split(table))

    for failure in failures[:40]:
        print(failure)
    print(f'{len(failures)} differences' if failures else 'PASS')
    sys.exit(bool(failures))


if __name__ == '__main__':
    main()
