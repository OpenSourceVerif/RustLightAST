#!/usr/bin/env python3
"""Run the Rust sources of `memory/`, the tests of the memory model, with the
Lean semantics, and compare with what rustc and Miri say about them.

    python3 tests-lean/memory.py [NAME-PREFIX...] [-v]

prints the cases whose outcome in Lean is wrong, or with -v every case. Without
prefixes it writes the table `memory/STATUS.md`. The exit code is 1 if rustc and
Miri do not confirm what a source expects, or if Lean gives another value.

The name of a source is a letter for its group, a topic, and what it is:

    X_topic.rs            every case runs, and gives a value or panics
    X_topic__ub.rs        rustc accepts it, and every case is undefined behaviour
    X_topic__rejected.rs  rustc rejects every case

In the last two the line before a case says what is wrong with it:

    // expect: ub KIND            undefined behaviour of one of these kinds:
        dangling    access to memory that was freed or whose scope ended
        uninit      read of uninitialised memory
        bounds      pointer outside of its memory
        null        access through a pointer without memory (no provenance)
        alias       violation of Tree Borrows
        readonly    write to an immutable static or a constant
        free        double free, or free of what is not a block of the heap
        invalid     value that its type does not have
        align       access or reference at an address that is not aligned
        other       what is undefined for a single function: overlapping copies,
                    overflow in unchecked_add, unreachable_unchecked, ...
    // expect: rejected E0499     the error of rustc; `lifetime` for the error
                                  "lifetime may not live long enough", and
                                  `binding` for a pattern with `ref`, `mut` or `&`
                                  below a reference that is matched implicitly

An error in a function above a case, but below the case before, is one of that
case. What rustc and Miri say is kept in `memory/expected.json`; only sources that
are new or changed run again. The aliasing rules are the ones of Tree Borrows.
"""
from __future__ import annotations

import collections
import concurrent.futures
import hashlib
import json
import pathlib
import re
import subprocess
import sys
import tempfile

from check import HERE, LEAN, RUSTC, run
from coverage import MARK, RUSTLIGHT, compile_and_run

MEMORY = HERE / 'memory'
EXPECTED = MEMORY / 'expected.json'
MIRI = [pathlib.Path.home() / '.rustup/toolchains/nightly-2026-09-17-aarch64-apple-darwin/bin/miri',
        '--sysroot', pathlib.Path.home() / 'Library/Caches/org.rust-lang.miri',
        '--edition', '2024', '-A', 'warnings', '-Zmiri-tree-borrows', '-Zmiri-ignore-leaks']
WORKERS = 5
# What Miri says for each kind; the first line that fits counts. The text is the
# message, and after it the code where it happens.
MIRI_SAYS = [
    (r'through <(\d+|wildcard)>.* is forbidden', 'alias'),
    (r'null |\[noalloc\]', 'null'),
    (r'read-only', 'readonly'),
    (r'uninitialized', 'uninit'),
    (r'^deallocating|incorrect layout on deallocation', 'free'),
    (r'has been freed(?s:.*)dealloc', 'free'),
    (r'has been freed|use-after-free', 'dangling'),
    (r'(beyond|from) the end|beyond the bounds|before the beginning|pointer arithmetic|both derived from the same|not in-bounds', 'bounds'),
    (r'with alignment \d+, but alignment|unaligned (reference|box)', 'align'),
    (r'constructing invalid value|enum value has invalid tag|uninhabited enum variant|interpreting an invalid|does not point to a function', 'invalid'),
    # A value of the type `!` is found out when it is read, or later.
    (r'entering unreachable code', 'other invalid'),
    (r'calling a function|overflow computing|has smaller address', 'other'),
    (r'overlapping|unreachable|`assume` called|arithmetic overflow|without remainder', 'other'),
]

Case = collections.namedtuple('Case', 'name expected lean status')


class Source:
    """A source file, and what it expects of its cases."""

    def __init__(self, path):
        self.path, self.text = path, path.read_text()
        self.group = path.stem[0]
        self.kind = (path.stem.split('__') + ['run'])[1]
        self.hash = hashlib.sha256('\n'.join([*map(str, RUSTC + MIRI[1:]), self.text]).encode()).hexdigest()[:16]
        self.names, self.expect, self.lines, start = [], {}, {}, 1
        lines = self.text.split('\n')
        for i, line in enumerate(lines, 1):
            if found := re.match(r'pub fn (case_\w+)\(\)', line):
                name = found[1]
                self.names.append(name)
                if self.kind != 'run':
                    self.expect[name] = (re.findall(r'^// expect: (.*)$', lines[i - 2]) or ['nothing'])[0]
                end = i if line.endswith('}') else lines.index('}', i) + 1
                self.lines[name], start = range(start, end + 1), end + 1
        self.expected, self.messages, self.problems, self.cases = {}, {}, [], []

    def confirmed(self):
        return not self.problems and len(self.expected) == len(self.names)


def rustc_errors(source):
    """The errors of rustc: for each its line, its code, and its message."""
    with tempfile.TemporaryDirectory() as directory:
        done = subprocess.run([*RUSTC, '-A', 'warnings', '--crate-type', 'lib', '--emit=metadata', '--error-format=json',
                               '--out-dir', directory, source.path], text=True, capture_output=True)
    for line in done.stderr.splitlines():
        error = json.loads(line)
        spans = [s for s in error['spans'] if s['is_primary']]
        if error['level'] == 'error' and spans:
            span = spans[0]
            while span['expansion']:  # In a macro: where it is used.
                span = span['expansion']['span']
            message = error['message']
            code = ('lifetime' if message.startswith('lifetime may not live long enough')
                    else 'binding' if message.endswith('within an implicitly-borrowing pattern')
                    else (error['code'] or {}).get('code'))
            yield span['line_start'], code, message


def confirm_rejected(source):
    errors = list(rustc_errors(source))
    for name in source.names:
        found = [(code, message) for line, code, message in errors if line in source.lines[name]]
        if [f'rejected {code}' for code, _ in found] == [source.expect[name]]:
            source.expected[name], source.messages[name] = source.expect[name], found[0][1]
        else:
            source.problems.append(f'{name}: expected {source.expect[name]}, rustc: {found}')
    for line, code, message in errors:
        if not any(line in lines for lines in source.lines.values()):
            source.problems.append(f'line {line}: {code} {message}')


def undefined(text):
    """The message of Miri, and the kinds it can stand for."""
    found = re.search(r'^error: Undefined Behavior: (.*)\n(?s:(.*?))occurred here', text, flags=re.M)
    if not found:
        # The library looks itself at what some of its functions ask for.
        found = re.search(r'^unsafe precondition\(s\) violated: (.*)', text, flags=re.M)
        return (found[1], ['other']) if found else (text.strip(), [])
    message = re.sub(r'\b(alloc)\d+|\b(0x)[0-9a-f]+(?=\[alloc)|<\d+>', lambda m: m[1] or m[2] or '<tag>', found[1])
    return message, next((kinds.split() for pattern, kinds in MIRI_SAYS if re.search(pattern, '\n'.join(found.groups()))), [])


def confirm_ub(source, name):
    with tempfile.TemporaryDirectory() as directory:
        program = pathlib.Path(directory) / 'main.rs'
        program.write_text(f'mod source {{ include!("{source.path}"); }}\nfn main() {{ source::{name}(); }}\n')
        done = subprocess.run([*MIRI, program], text=True, capture_output=True, timeout=60)
    message, kinds = undefined(done.stderr)
    if source.expect[name] in [f'ub {k}' for k in kinds]:
        source.expected[name], source.messages[name] = source.expect[name], message
    else:
        source.problems.append(f'{name}: expected {source.expect[name]}, Miri: {kinds} {message}')


def confirm_run(sources):
    """Run the cases of the sources, as one program, with rustc and with Miri."""
    with tempfile.TemporaryDirectory() as directory:
        directory = pathlib.Path(directory)
        # rustc's own checks also stop accesses without bytes at null, which are defined.
        outcomes = compile_and_run(sources, directory, ('-C', 'debug-assertions=off'))
        text = outcomes
        if isinstance(outcomes, dict):
            done = subprocess.run([*MIRI, directory / 'main.rs'], text=True, capture_output=True, timeout=300)
            by_miri = {(int(i), n): r for i, n, r in re.findall(rf'^{MARK}(\d+) (\w+)\t(.*)$', done.stdout, flags=re.M)}
            # The two versions of the library may word a panic in another way.
            wrong = [key for key, r in outcomes.items() if r != by_miri.get(key) and not
                     (r.startswith('panic') and by_miri.get(key, '').startswith('panic'))]
            text = f'{wrong[0][1]}: rustc: {outcomes[wrong[0]]}, Miri: {by_miri.get(wrong[0])} {undefined(done.stderr)[0]}' if wrong else None
    if text and len(sources) > 1:  # find the source that is wrong
        for source in sources:
            confirm_run([source])
    elif text:
        sources[0].problems.append(text)
    else:
        for i, source in enumerate(sources):
            source.expected = {n: outcomes[i, n] for n in source.names}


def confirm(sources):
    """Fill in what rustc and Miri say, from the cache where it is up to date."""
    known = json.loads(EXPECTED.read_text()) if EXPECTED.exists() else {}
    fresh = []
    for source in sources:
        entry = known.get(source.path.name, {})
        if entry.get('hash') == source.hash:
            source.expected, source.messages = entry['cases'], entry.get('messages', {})
        else:
            fresh.append(source)

    def accepted(source):
        source.problems += [f'line {line}: {code} {message}' for line, code, message in rustc_errors(source)]

    with concurrent.futures.ThreadPoolExecutor(WORKERS) as pool:
        by_kind = lambda kind: [s for s in fresh if s.kind == kind]
        jobs = [pool.submit(confirm_rejected, s) for s in by_kind('rejected')]
        jobs += [pool.submit(accepted, s) for s in by_kind('ub') + by_kind('run')]
        jobs += [pool.submit(confirm_ub, s, n) for s in by_kind('ub') for n in s.names]
        runs = by_kind('run')
        jobs += [pool.submit(confirm_run, runs[i::WORKERS]) for i in range(min(WORKERS, len(runs)))]
        for job in jobs:
            job.result()
    if fresh:
        known.update({s.path.name: {'hash': s.hash, 'cases': {n: s.expected[n] for n in s.names},
                                    **({'messages': {n: s.messages[n] for n in s.names}} if s.messages else {})}
                      for s in fresh if s.confirmed()})
        there = {p.name for p in MEMORY.glob('*.rs')}
        known = {name: entry for name, entry in sorted(known.items()) if name in there}
        EXPECTED.write_text(json.dumps(known, indent=1, ensure_ascii=False) + '\n')


def status(expected, lean):
    """What the outcome of Lean is next to the expected one."""
    if expected is None:
        return 'not confirmed'
    if lean.removesuffix(', leaks') == expected:  # Rust programs may leak
        return 'same'
    if lean in ('stuck', 'out of fuel', 'no outcome'):
        return lean
    verdict, _, what = expected.partition(' ')
    if refused := re.match(r'refused \((\w+)(?:.*?\): (.*))?', lean):
        stage, why = refused[1], refused[2] or ''
        if verdict == 'rejected':
            if re.match(rf'{what}\b', why):
                return 'same'
            return 'other code' if stage == 'borrow' or re.match(r'E\d{4}\b|lifetime\b|binding\b', why) else stage
        return 'refused' if stage == 'borrow' else stage
    if lean.startswith('ub'):
        return {'ub': 'other kind', 'rejected': 'found when run'}.get(verdict, 'ub')
    return {'ub': 'ub not found', 'rejected': 'not rejected'}.get(verdict, 'differs')


def with_lean(source):
    try:
        done = subprocess.run([RUSTLIGHT, source.path, *source.names], text=True, capture_output=True, timeout=60)
        lines = done.stdout.splitlines()
    except subprocess.TimeoutExpired:
        lines = []
    outcomes = dict(line.split('\t', 1) for line in lines if '\t' in line)
    for name in source.names:
        expected = source.expected.get(name) or source.expect.get(name)
        lean = outcomes.get('*') or outcomes.get(name, 'no outcome')
        source.cases.append(Case(name, expected, lean, status(expected, lean)))


WORDS = {
    'parse': '不能解析', 'resolve': '名字找不到', 'type': '类型检查不接受', 'instance': '收集实例时拒绝',
    'stuck': '**运行时卡住**', 'out of fuel': '**步数用完**', 'no outcome': '**没有输出**',
    'differs': '**结果不同**', 'ub': '**误报未定义行为**', 'refused': '**借用检查误拒**',
    'ub not found': '**没有发现未定义行为**', 'other kind': '是未定义行为，但种类不同',
    'not rejected': '**没有拒绝**', 'other code': '拒绝了，但错误码不同', 'found when run': '运行时才发现',
    'not confirmed': '**rustc 和 Miri 没有确认**',
}
WRONG = ('differs', 'ub', 'refused', 'stuck', 'out of fuel', 'no outcome', 'ub not found', 'not rejected')
RIGHT_BUT = ('other kind', 'other code', 'found when run')
GROUPS = {
    'A': '静态内存', 'B': '切片', 'C': '裸指针', 'D': '内部可变性', 'E': '未初始化的内存和手动管理的内存',
    'F': '会增长的容器', 'G': 'drop', 'H': '共享所有权', 'I': '借用检查', 'J': 'unsafe 代码的别名规则（Tree Borrows）',
    'K': '类型推断和标准库', 'L': '循环、迭代器、赋值、闭包、字符串、`ref` 模式、部分移动和函数体里的项', 'M': '字节和布局', 'N': '数值地址', 'O': '用 union 换类型',
    'P': '分配和释放', 'Q': '裸指针的函数', 'R': '对齐', 'S': '用 unsafe 写的数据结构和惯用法', 'T': '别名规则：字节和换过类型的指针',
    'V': '联合体（union）', 'W': '布局属性、判别值、函数指针、取地址的宏、unsafe trait',
}
KINDS = {'run': '正常运行', 'ub': '未定义行为', 'rejected': '应当拒绝'}


def notes(source):
    """Why cases of the source did not pass."""
    reasons = collections.defaultdict(list)
    for case in source.cases:
        if case.status != 'same':
            said = re.sub(r'^refused \([^)]*\)(: )?', '', case.lean)
            what = [said] if case.status not in ('stuck', 'out of fuel', 'no outcome', 'ub not found', 'not rejected') and said else []
            if source.kind != 'run' and case.status in WRONG + RIGHT_BUT:
                what.append('应报 ' + case.expected.split()[1])
            reasons[WORDS[case.status] + (f'（{"，".join(what)}）' if what else '')].append(case.name.removeprefix('case_'))
    everything = len(reasons) == 1 and len(next(iter(reasons.values()))) == len(source.names)
    return '；'.join(why if everything else f'{", ".join(f"`{n}`" for n in names)}：{why}' for why, names in reasons.items())


def table(sources):
    count = collections.Counter((s.kind, c.status == 'same') for s in sources for c in s.cases)
    lines = ['# 内存模型的测试结果', '',
             '由 `python3 tests-lean/memory.py` 生成，不要手改。每个用例应有的结果由 rustc 1.94.0 和 Miri（Tree Borrows）确认，'
             '记在 [expected.json](expected.json) 里；再从同一份源码在 Lean 里运行。', '',
             '| 种类 | 文件 | 用例 | 通过 | 通过的条件 |', '| --- | --- | --- | --- | --- |']
    condition = {'run': '返回值或 panic 的信息和 rustc 相同', 'ub': '运行时报告同一种未定义行为', 'rejected': '运行之前拒绝，错误码和 rustc 相同'}
    for kind, word in KINDS.items():
        files = [s for s in sources if s.kind == kind]
        lines.append(f'| {word} | {len(files)} | {count[kind, True] + count[kind, False]} | {count[kind, True]} | {condition[kind]} |')
    for group, title in GROUPS.items():
        lines += ['', f'## {group}. {title}', '', '| 文件 | 种类 | 通过 | 没有通过的用例和原因 |', '| --- | --- | --- | --- |']
        for s in sources:
            if s.group == group:
                passed = sum(c.status == 'same' for c in s.cases)
                lines.append(f'| [{s.path.stem}]({s.path.name}) | {KINDS[s.kind]} | {passed}/{len(s.cases)} | {notes(s)} |'.replace('||', r'\|\|'))
    return '\n'.join(lines) + '\n'


def main():
    arguments = sys.argv[1:]
    verbose = '-v' in arguments
    prefixes = tuple(a for a in arguments if a != '-v')
    run(['lake', 'build', 'rustlight'], cwd=LEAN)
    sources = [Source(p) for p in sorted(MEMORY.glob('*.rs')) if not prefixes or p.stem.startswith(prefixes)]
    confirm(sources)
    with concurrent.futures.ThreadPoolExecutor(WORKERS) as pool:
        list(pool.map(with_lean, sources))

    cases = [(s, c) for s in sources for c in s.cases]
    lists = [('wrong', WRONG), ('right, but with another code or kind, or only when run', RIGHT_BUT)]
    for title, statuses in [('all cases', WORDS.keys() | {'same'})] if verbose else lists:
        chosen = [(s, c) for s, c in cases if c.status in statuses]
        print(f'{title}: {len(chosen)}')
        for s, c in chosen:
            print(f'  {s.path.stem} {c.name}: {c.status}; expected: {c.expected}; Lean: {c.lean}')
    problems = [f'{s.path.name}: {p}' for s in sources for p in s.problems]
    if problems:
        print(f'not confirmed by rustc and Miri: {len(problems)}', *problems, sep='\n  ')
    count = collections.Counter(c.status for _, c in cases)
    print(f'{len(sources)} files, {len(cases)} cases:', ', '.join(f'{n} {k}' for k, n in count.most_common()))
    if not prefixes:
        (MEMORY / 'STATUS.md').write_text(table(sources))
    sys.exit(bool(problems or count['differs']))


if __name__ == '__main__':
    main()
