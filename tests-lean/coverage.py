#!/usr/bin/env python3
"""Run the Rust sources of `coverage/`, one or more for each of the 212 features
of the coverage table, with rustc and with the Lean semantics.

    python3 tests-lean/coverage.py [NUMBER...] [-v]

prints the cases whose outcome in Lean is not the one of rustc, without those
that Lean refuses to run, or with -v every case. When all features are run it
writes the table `coverage/STATUS.md`. The exit code is 1 if rustc does not make
of a source what it should, or if Lean gives another value than rustc.

The first lines of a source say what it is about:

    // 87. Ownership & Drop / Move / Use After Move: the example of the table
    // part: a part of the feature that has a source of its own
    // expect: rejected E0382       rustc must report this error
    // expect: exit 3               `main` must end with this exit code
    // with: module support/182_utils.rs     another file (module, crate, proc-macro)
"""
from __future__ import annotations

import collections
import concurrent.futures
import pathlib
import re
import subprocess
import sys
import tempfile

from check import HERE, LEAN, OUTCOME, RUSTC, SHOW, run

COVERAGE = HERE / 'coverage'
RUSTLIGHT = LEAN / '.lake/build/bin/rustlight'
MARK = '@case '
# Runs of the cases, in a module so that the names of a source do not matter.
# Arrays and tuples are shown as Lean shows them: `(i32 1, bool true)`.
SHOW_MORE = '''impl Show for () { fn show(self) -> String { "unit".into() } }
fn list(items: Vec<String>) -> String { format!("({})", items.join(", ")) }
impl<T: Show, const N: usize> Show for [T; N] { fn show(self) -> String { list(self.map(T::show).into()) } }
''' + ''.join('impl<{}> Show for ({},) {{ fn show(self) -> String {{ list(vec![{}]) }} }}\n'.format(
    ', '.join(f'{t}: Show' for t in ts), ', '.join(ts), ', '.join(f'self.{i}.show()' for i in range(len(ts))))
    for ts in ('ABCDEFGH'[:n] for n in range(1, 9)))
HARNESS = '\nmod harness_of_the_test {\n' + (SHOW + SHOW_MORE + OUTCOME) \
    .replace('trait Show', 'pub trait Show').replace('fn hook', 'pub fn hook').replace('fn outcome', 'pub fn outcome') + '}\n'

Case = collections.namedtuple('Case', 'name rustc lean status')


class Source:
    """A source file and what its first lines say."""

    def __init__(self, path):
        self.path, self.text = path, path.read_text()
        number, self.feature, self.example = re.match(r'// (\d+)\. (.*?): (.*)\n', self.text).groups()
        self.number = int(number)
        field = lambda name: (re.findall(rf'^// {name}: (.*)$', self.text, flags=re.M) or [None])[0]
        self.part, self.expect = field('part'), tuple((field('expect') or '').split())
        self.support = re.findall(r'^// with: (\S+) (\S+)$', self.text, flags=re.M)
        self.names = re.findall(r'^pub fn (case_\w+)\(', self.text, flags=re.M) or ['main']
        self.alone = bool(self.expect or self.support or re.search(r'\bcrate\b', self.text))
        self.cases, self.problem = [], None


def support(source, directory):
    """Put the other files of a source into the directory; the options for rustc."""
    options = []
    for kind, name in source.support:
        text = (COVERAGE / name).read_text()
        name = re.sub(r'^support/\d+_', '', name)
        (directory / name).write_text(text)
        if kind != 'module':
            crate = name.removesuffix('.rs')
            kind = {'crate': 'rlib'}.get(kind, kind)
            run([*RUSTC, '--crate-type', kind, '--crate-name', crate, '--extern', 'proc_macro', '--out-dir', '.', name], cwd=directory)
            built, = directory.glob(f'lib{crate}.*')
            options += ['--extern', f'{crate}={built}']
    return options


def compile_and_run(sources, directory, options=()):
    """The outcomes by source and case, from one program: a single source is its
    root, several are its modules. Or a text that says what is wrong."""
    root = len(sources) == 1
    if root and sources[0].names == ['main']:
        program = sources[0].text
    else:
        program = sources[0].text if root else '\n'.join(f'mod s{i} {{ include!("{s.path}"); }}' for i, s in enumerate(sources))
        program += HARNESS + 'fn main() {\nharness_of_the_test::hook();\n' + ''.join(
            f'let r = harness_of_the_test::outcome({"" if root else f"s{i}::"}{n}); println!("\\n{MARK}{i} {n}\\t{{r}}");\n'
            for i, s in enumerate(sources) for n in s.names) + '}\n'
    (directory / 'main.rs').write_text(program)
    built = subprocess.run([*RUSTC, '--cap-lints', 'allow', *options, '-o', 'main', 'main.rs'],
                           cwd=directory, text=True, capture_output=True)
    if built.returncode:
        return f'rustc rejects it:\n{built.stderr}'
    ran = subprocess.run([directory / 'main'], cwd=directory, text=True, capture_output=True, stdin=subprocess.DEVNULL, timeout=60)
    if sources[0].expect:
        return {(0, 'main'): f'exit {ran.returncode}'}
    outcomes = {(int(i), n): r for i, n, r in re.findall(rf'^{MARK}(\d+) (\w+)\t(.*)$', ran.stdout, flags=re.M)}
    if len(outcomes) != sum(len(s.names) for s in sources):
        return f'it does not run to its end:\n{ran.stderr}'
    return outcomes


def with_rustc(sources):
    """The outcomes of the cases of each source, by name."""
    source = sources[0]
    with tempfile.TemporaryDirectory() as directory:
        directory = pathlib.Path(directory)
        if source.expect and source.expect[0] == 'rejected':
            built = subprocess.run([*RUSTC, '--crate-type', 'lib', '--emit=metadata', '--out-dir', directory, source.path],
                                   text=True, capture_output=True)
            found = sorted(set(re.findall(r'^error\[(E\d+)\]', built.stderr, flags=re.M)))
            if found != [source.expect[1]]:
                source.problem = f'rustc reports {found}'
            return [dict.fromkeys(source.names, f'rejected {source.expect[1]}')]
        outcomes = compile_and_run(sources, directory, support(source, directory) if source.support else ())
    if isinstance(outcomes, str):
        if len(sources) > 1:  # find the source that is wrong
            return [r for s in sources for r in with_rustc([s])]
        source.problem = outcomes
        return [{}]
    if source.expect and outcomes[0, 'main'] != ' '.join(source.expect):
        source.problem = outcomes[0, 'main']
    return [{n: outcomes[i, n] for n in s.names} for i, s in enumerate(sources)]


def with_lean(source):
    """The outcomes of the cases by name."""
    with tempfile.TemporaryDirectory() as directory:
        crate = source.path
        if any(kind == 'module' for kind, _ in source.support):  # a crate of several files
            crate = pathlib.Path(directory)
            support(source, crate)
            (crate / 'main.rs').write_text(source.text)
        done = subprocess.run([RUSTLIGHT, crate, *source.names], text=True, capture_output=True, timeout=120)
    outcomes = dict(line.split('\t', 1) for line in done.stdout.splitlines())
    return {n: outcomes.get('*') or outcomes.get(n, 'refused (parse)') for n in source.names}


def status(rustc, lean):
    """What the outcome of Lean is next to the one of rustc."""
    stage = re.match(r'refused \((\w+)', lean)
    if (rustc or '').startswith('rejected'):
        if stage:  # by a check, or because the program uses something unknown?
            unknown = stage[1] in ('parse', 'instance') or 'cannot find' in lean or 'not supported' in lean
            return stage[1] if unknown else 'rejected'
        return 'rejected when run' if re.match('stuck|ub ', lean) else 'not rejected'
    if stage:
        return stage[1]
    if lean in ('stuck', 'out of fuel'):
        return lean
    if lean.startswith('ub '):
        return 'undefined'
    codes = {'exit 0': lean == 'unit' or lean.startswith('Ok('), 'exit 1': lean.startswith('Err('), 'exit 101': lean.startswith('panic')}
    return 'same' if rustc == lean.removesuffix(', leaks') or codes.get(rustc) else 'differs'


def check(sources):
    """Fill in the cases of the sources; they are compiled as one program."""
    for source, rustc in zip(sources, with_rustc(sources)):
        lean = with_lean(source)
        source.cases = [Case(n, rustc.get(n), lean[n], status(rustc.get(n), lean[n])) for n in source.names]


def check_all(sources):
    # A new program takes macOS a third of a second to admit, one at a time.
    together = [s for s in sources if not s.alone]
    count = min(10, len(together))
    groups = [together[i::count] for i in range(count)] + [[s] for s in sources if s.alone]
    with concurrent.futures.ThreadPoolExecutor() as pool:
        list(pool.map(check, groups))


GOOD = ('same', 'rejected', 'rejected when run')
WORDS = {
    'parse': '不能解析', 'resolve': '名字找不到', 'type': '类型检查不接受', 'borrow': '借用检查不接受', 'instance': '找不到要运行的函数',
    'stuck': '**运行时卡住**', 'out of fuel': '**步数用完**', 'undefined': '**误报未定义行为**', 'differs': '**结果不同**', 'not rejected': '**没有拒绝**',
    'rejected when run': '运行时才发现',
}


def notes(sources):
    """What the table says about the cases of a feature that have another
    outcome than `same`: the cases by source and status."""
    parts = []
    for source in sources:
        names = collections.defaultdict(list)
        for case in source.cases:
            if case.status in WORDS:
                names[case.status].append(case.name.removeprefix('case_'))
        for word, cases in names.items():
            whole = len(cases) == len(source.cases)
            title = source.part or (f'应报 {source.expect[1]}' if source.expect and source.expect[0] == 'rejected' else None)
            parts.append(f'{title if whole and title else ", ".join(f"`{c}`" for c in cases)}：{WORDS[word]}')
    return '；'.join(parts)


def table(sources):
    features = collections.defaultdict(list)
    for source in sources:
        features[source.number].append(source)
    lines, totals, group = [], collections.Counter(), None
    for number, parts in sorted(features.items()):
        good = [c.status in GOOD for s in parts for c in s.cases]
        result = '全部' if all(good) else '部分' if any(good) else '无'
        totals[result] += 1
        first, second, third = parts[0].feature.split(' / ', 2)
        if first != group:
            group = first
            lines += ['', f'## {first}', '', '| 编号 | 特性 | 通过 | 用例 | 没有通过的用例和原因 |', '| --- | --- | --- | --- | --- |']
        file = min((s.path.name for s in parts), key=len)
        lines.append(f'| {number} | [{second} / {third}]({file}) | {result} | {sum(good)}/{len(good)} | {notes(parts)} |'
                     .replace('||', r'\|\|'))
    cases = [c for s in sources for c in s.cases]
    head = f'''# 覆盖表各特性的测试结果

由 `python3 tests-lean/coverage.py` 生成，不要手改。特性的编号和名字来自覆盖表（Coverage-New）。

{len(features)} 个特性，{len(sources)} 个 Rust 源文件，{len(cases)} 个用例。每个用例先由 rustc 1.94.0 运行，再从同一份源码经前端和检查在 Lean 里运行。

| 通过 | 特性数 | 含义 |
| --- | --- | --- |
| 全部 | {totals["全部"]} | 所有用例和 rustc 一致 |
| 部分 | {totals["部分"]} | 有的用例一致，有的没有通过 |
| 无 | {totals["无"]} | 没有一致的用例 |

“一致”指返回值相同，或 panic 的原因相同。rustc 应当拒绝的程序，Lean 在检查时拒绝或运行时卡住都算一致。一个源文件里只要有一处不能解析，整个文件的用例都不能运行，所以能支持的部分和不能支持的部分放在不同的文件里。
'''
    return head + '\n'.join(lines) + '\n'


def main():
    arguments = sys.argv[1:]
    verbose = '-v' in arguments
    numbers = [int(a) for a in arguments if a != '-v']
    run(['lake', 'build', 'rustlight'], cwd=LEAN)
    sources = [Source(p) for p in sorted(COVERAGE.glob('*.rs'))]
    sources = [s for s in sources if not numbers or s.number in numbers]
    check_all(sources)
    for source in sources:
        for case in source.cases:
            if verbose or case.status in ('stuck', 'undefined', 'out of fuel', 'differs', 'not rejected'):
                print(f'{source.path.stem} {case.name}: {case.status}; rustc: {case.rustc}; Lean: {case.lean}')
    problems = [f'{s.path.name}: {s.problem}' for s in sources if s.problem]
    print(*problems, sep='\n', end='\n' if problems else '')
    count = collections.Counter(c.status for s in sources for c in s.cases)
    print(f'{len({s.number for s in sources})} features, {sum(count.values())} cases:', ', '.join(f'{n} {k}' for k, n in count.most_common()))
    if not numbers:
        (COVERAGE / 'STATUS.md').write_text(table(sources))
    sys.exit(bool(problems or count['differs'] or count['undefined']))


if __name__ == '__main__':
    main()
