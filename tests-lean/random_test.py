#!/usr/bin/env python3
"""Compare the whole pipeline with rustc on random programs.

    python3 tests-lean/random_test.py [FUNCTIONS [SEED]]

A function that rustc rejects (which the generator does not avoid in every case)
is left out. The programs are about the order of evaluation, assignments inside operands,
temporaries, scopes, moves of boxes, patterns, closures and loops.
"""
from __future__ import annotations

import pathlib
import random
import re
import subprocess
import sys
import tempfile

from check import LEAN, OUTCOME, RUSTC, SHOW, run, rust

HEADER = '''
#[derive(Clone, Copy)]
pub struct P { a: u8, b: (u8, bool) }
#[derive(Clone, Copy)]
pub enum E { A, B(u8), C { x: i32, y: bool } }
#[derive(Clone)]
pub enum L { Nil, Cons(u8, Box<L>) }
pub fn sum(l: &L) -> u8 { match l { L::Nil => 0u8, L::Cons(x, rest) => *x ^ sum(&**rest) } }
pub fn swap(a: &mut u8, b: &mut u8) { let t = *a; *a = *b; *b = t; }
pub fn pick<T: Clone>(c: bool, x: &T, y: &T) -> T { if c { x.clone() } else { y.clone() } }
pub trait Size { fn size(x: &Self) -> u8; }
impl Size for u8 { fn size(x: &u8) -> u8 { *x } }
impl Size for bool { fn size(x: &bool) -> u8 { if *x { 1u8 } else { 2u8 } } }
impl<T: Size> Size for Box<T> { fn size(x: &Box<T>) -> u8 { <T as Size>::size(&**x) & 127u8 } }
pub fn measure<T: Size>(x: T) -> u8 { <T as Size>::size(&x) }
'''
# The digest of a value; `mix` never overflows.
HEADER += '''
pub fn mix(a: u32, b: u32) -> u32 { (a % 65521u32) * 31u32 + b % 65521u32 }
pub fn d_int(x: i32) -> u32 { x as u32 }
pub fn d_bool(x: bool) -> u32 { x as u32 + 5u32 }
pub fn d_pair(x: (u8, i32)) -> u32 { mix(x.0 as u32, d_int(x.1)) }
pub fn d_array(x: [u8; 3]) -> u32 { mix(x[0] as u32, mix(x[1] as u32, x[2] as u32)) }
pub fn d_p(x: P) -> u32 { mix(x.a as u32, mix(x.b.0 as u32, d_bool(x.b.1))) }
pub fn d_e(x: E) -> u32 { match x { E::A => 1u32, E::B(a) => mix(2u32, a as u32), E::C { x, y } => mix(d_int(x), d_bool(y)) } }
pub fn d_l(x: L) -> u32 { match x { L::Nil => 3u32, L::Cons(a, rest) => mix(a as u32, d_l(*rest)) } }
'''
DIGEST = {
    'u8': '{} as u32', '(u8, u8)': 'mix({0}.0 as u32, {0}.1 as u32)', 'i32': 'd_int({})', 'bool': 'd_bool({})', '(u8, i32)': 'd_pair({})', '[u8; 3]': 'd_array({})',
    'P': 'd_p({})', 'E': 'd_e({})', 'Box<u8>': '*{} as u32', 'Box<E>': 'd_e(*{})', '(Box<u8>, u8)': 'mix(*{0}.0 as u32, {0}.1 as u32)',
    'L': 'd_l({})',
}
COPY = ['u8', 'i32', 'bool', '(u8, i32)', '(u8, u8)', '[u8; 3]', 'P', 'E']
OWNED = ['Box<u8>', 'Box<E>', '(Box<u8>, u8)', 'L']


class Gen:
    def __init__(self, rng):
        self.rng = rng
        self.count = 0
        self.functions = []  # name, parameter types, result

    def name(self, prefix='v'):
        self.count += 1
        return f'{prefix}{self.count}'

    def pick(self, scope, ty, writable=False):
        names = [n for n, (t, mut) in scope.items() if t == ty and (mut or not writable)]
        return self.rng.choice(names) if names else None

    # Expressions. `scope`: name -> (type, may be assigned to).

    def leaf(self, ty, scope):
        x = self.pick(scope, ty)
        if x and self.rng.random() < 0.75:
            return x if ty in COPY else f'{x}.clone()'
        r = self.rng
        return {
            'u8': lambda: f'{r.choice([0, 1, 2, 3, 7, 200, 255])}u8',
            'i32': lambda: r.choice(['0i32', '5i32', '-1i32', '1000i32', '-2147483648i32']),
            'bool': lambda: r.choice(['true', 'false']),
            '(u8, i32)': lambda: '(4u8, -9i32)',
            '(u8, u8)': lambda: r.choice(['(1u8, 7u8)', '(200u8, 0u8)']),
            '[u8; 3]': lambda: '[1u8, 2u8, 3u8]',
            'P': lambda: '(P { b: (5u8, true), a: 6u8 })',
            'E': lambda: r.choice(['E::A', 'E::B(9u8)', '(E::C { y: true, x: 3i32 })']),
            'Box<u8>': lambda: 'Box::new(8u8)',
            'Box<E>': lambda: 'Box::new(E::B(1u8))',
            '(Box<u8>, u8)': lambda: '(Box::new(2u8), 3u8)',
            'L': lambda: 'L::Nil',
        }[ty]()

    def expr(self, ty, depth, scope):
        if depth <= 0:
            return self.leaf(ty, scope)
        r = self.rng
        if r.random() < 0.25:
            return self.reread(ty, depth, scope)
        sub = lambda t: self.expr(t, depth - 1, scope)
        forms = [lambda: self.leaf(ty, scope), lambda: self.block(ty, depth - 1, scope),
                 lambda: f'(if {sub("bool")} {self.block(ty, depth - 1, scope)} else {self.block(ty, depth - 1, scope)})',
                 lambda: self.match(ty, depth, scope), lambda: self.effect(ty, depth, scope),
                 lambda: self.closure(ty, depth, scope),
                 lambda: f'pick({sub("bool")}, &{sub(ty)}, &{sub(ty)})', lambda: f'(*&{sub(ty)}).clone()']
        calls = [f for f in self.functions if f[2] == ty]
        if calls:
            name, params, _ = r.choice(calls)
            forms.append(lambda: f'{name}({", ".join(sub(p) for p in params)})')
        pair = lambda t, ops: f'({sub(t)} {r.choice(ops.split())} {sub(t)})'
        own = {
            'u8': [lambda: pair('u8', '+ - * / % & | ^ & | ^'),
                   lambda: f'({sub("u8")} {r.choice(["<<", ">>"])} ({sub("u8")} % 8u8))',
                   lambda: f'({sub("i32")} as u8)', lambda: f'{sub("(u8, i32)")}.0', lambda: f'{sub("P")}.b.0',
                   lambda: f'{sub("[u8; 3]")}[{sub("u8")} as usize % 3usize]', lambda: f'{sub("[u8; 3]")}[{r.randrange(3)}]',
                   lambda: f'(*{sub("Box<u8>")})', lambda: f'(*{sub("(Box<u8>, u8)")}.0)', lambda: f'sum(&{sub("L")})',
                   lambda: f'(!{sub("u8")})', lambda: f'measure({sub(r.choice(["u8", "bool", "Box<u8>"]))})'],
            'i32': [lambda: pair('i32', '+ - * / % & | ^ & | ^'), lambda: f'({sub("u8")} as i32)',
                    lambda: f'(-{sub("i32")})', lambda: f'{sub("(u8, i32)")}.1', lambda: f'({sub("bool")} as i32)'],
            'bool': [lambda: pair('u8', '< <= > >= == !='),
                     lambda: pair('i32', '< <= > >= == !='),
                     lambda: pair('bool', '&& || && || & | ^ =='),
                     lambda: f'(!{sub("bool")})', lambda: f'{sub("P")}.b.1'],
            '(u8, i32)': [lambda: f'({sub("u8")}, {sub("i32")})'],
            '(u8, u8)': [lambda: f'({sub("u8")}, {sub("u8")})'],
            '[u8; 3]': [lambda: f'[{sub("u8")}, {sub("u8")}, {sub("u8")}]'],
            'P': [lambda: f'(P {{ b: ({sub("u8")}, {sub("bool")}), a: {sub("u8")} }})'],
            'E': [lambda: f'E::B({sub("u8")})', lambda: f'(E::C {{ y: {sub("bool")}, x: {sub("i32")} }})',
                  lambda: f'(*{sub("Box<E>")})'],
            'Box<u8>': [lambda: f'Box::new({sub("u8")})', lambda: f'{sub("(Box<u8>, u8)")}.0'],
            'Box<E>': [lambda: f'Box::new({sub("E")})'],
            '(Box<u8>, u8)': [lambda: f'({sub("Box<u8>")}, {sub("u8")})'],
            'L': [lambda: f'L::Cons({sub("u8")}, Box::new({sub("L")}))'],
        }[ty]
        return r.choice(own if r.random() < 0.6 else forms)()

    def effect(self, ty, depth, scope):
        """A block that assigns to a variable around it."""
        t = self.rng.choice(COPY + OWNED)
        x = self.pick(scope, t, True)
        if not x:
            return self.expr(ty, depth - 1, scope)
        return f'{{ {x} = {self.expr(t, depth - 1, scope)}; {self.expr(ty, depth - 1, scope)} }}'

    def reread(self, ty, depth, scope):
        """Read a variable before and after a later operand assigns to it."""
        r = self.rng
        x = self.pick(scope, 'u8', True)
        if not x:
            return self.expr(ty, depth - 1, scope)
        new = lambda: f'{{ {x} = {self.expr("u8", depth - 1, scope)}; {x} }}'
        bump = f'{{ {x} ^= {self.expr("u8", 0, scope)}; {x} }}'
        operands = [x, new(), x, bump]
        a, b, c = r.sample(operands, 3)
        return r.choice({
            'u8': [f'({a} ^ {b} ^ {c})', f'[{a}, {b}, {c}][{r.randrange(3)}]', f'({a} | {b})', f'(({a}, {b}).0 & {c})',
                   f'(|p: u8, q: u8| -> u8 {{ p ^ q }})({a}, {b})'],
            'i32': [f'({a} as i32 - {b} as i32)'],
            'bool': [f'({a} < {b})', f'({a} == {b} || {c} == 0u8)', f'({a} > 9u8 && {b} < 100u8)'],
            '(u8, i32)': [f'({a}, {b} as i32)'], '(u8, u8)': [f'({a}, {b})'],
            '[u8; 3]': [f'[{a}, {b}, {c}]'],
            'P': [f'(P {{ b: ({a}, {b} < {c}), a: {x} }})'],
            'E': [f'E::B({a} ^ {b})', f'(E::C {{ y: {a} < {b}, x: {c} as i32 }})'],
            'Box<u8>': [f'Box::new({a} ^ {b})'], 'Box<E>': [f'Box::new(E::B({b}))'],
            '(Box<u8>, u8)': [f'(Box::new({a}), {b})'],
            'L': [f'L::Cons({a}, Box::new(L::Cons({b}, Box::new(L::Nil))))'],
        }[ty])

    def closure(self, ty, depth, scope):
        t = self.rng.choice(COPY)
        x = self.name('c')
        body = self.expr(ty, depth - 1, {**scope, x: (t, False)})
        arg = self.expr(t, depth - 1, {})
        if self.rng.random() < 0.5:
            return f'(|{x}: {t}| -> {ty} {{ {body} }})({arg})'
        f = self.name('f')
        return f'{{ let mut {f} = |{x}: {t}| -> {ty} {{ {body} }}; {f}({arg}); {f}({self.expr(t, 0, {})}) }}'

    def pattern(self, ty, scope):
        """A pattern that may fail, and the scope of its variables."""
        r, x, y = self.rng, self.name(), self.name()
        return r.choice({
            'u8': [('0u8 | 7u8', {}), ('3u8..=200u8', {}), (f'{x} @ 1u8..=9u8', {x: 'u8'})],
            'i32': [('..=-1i32', {}), ('5i32', {}), (f'{x} @ 0i32..', {x: 'i32'})],
            'bool': [('true', {}), ('false', {})],
            '(u8, u8)': [(f'({x}, _) | (_, {x})', {x: 'u8'}), (f'({x}, 0u8) | (1u8, {x})', {x: 'u8'})],
            '(u8, i32)': [(f'(1u8 | 4u8, {x})', {x: 'i32'}), (f'({x}, -9i32 | 0i32)', {x: 'u8'})],
            '[u8; 3]': [(x, {x: ty})],
            'P': [(f'P {{ a: 6u8, b: ({x}, _) }}', {x: 'u8'}), (f'P {{ b: ({x}, true), a: {y} }}', {x: 'u8', y: 'u8'})],
            'E': [(f'E::B({x})', {x: 'u8'}), (f'E::C {{ y: {x}, .. }}', {x: 'bool'}), (f'{x} @ (E::A | E::B(_))', {x: 'E'})],
            'Box<u8>': [(x, {x: ty})], 'Box<E>': [(x, {x: ty})],
            '(Box<u8>, u8)': [(f'({x}, 3u8 | 0u8)', {x: 'Box<u8>'}), (f'({x}, {y})', {x: 'Box<u8>', y: 'u8'})],
            'L': [(f'L::Cons({x}, {y})', {x: 'u8', y: 'Box<L>'})],
        }[ty])

    def match(self, ty, depth, scope):
        r = self.rng
        t = r.choice(COPY + OWNED)
        arms = []
        for _ in range(r.randrange(1, 4)):
            pat, vs = self.pattern(t, scope)
            inner = {**scope, **{x: (u, False) for x, u in vs.items()}}
            # A guard may not assign to what is matched, so it only reads.
            fixed = {x: (u, False) for x, (u, _) in inner.items()}
            guard = f' if {self.expr("bool", 1, fixed)}' if r.random() < 0.3 else ''
            bytes_ = [x for x, u in vs.items() if u == 'u8']
            if bytes_ and r.random() < 0.4:
                guard = f' if {bytes_[0]} {r.choice(["<", ">"])} {r.choice([2, 5, 100])}u8'
            arms.append((pat + guard, self.expr(ty, depth - 1, inner)))
        scrutinee = self.expr(t, depth - 1, scope) if t in COPY else f'{self.expr(t, depth - 1, scope)}'
        last = self.expr(ty, depth - 1, scope)
        if len(arms) == 1 and r.random() < 0.6 and ' if ' not in arms[0][0]:
            pat, body = arms[0]
            extra = f' && {self.expr("bool", 1, scope)}' if r.random() < 0.3 else ''
            return f'(if let {pat.replace("0u8 | 7u8", "(0u8 | 7u8)")} = {{ {scrutinee} }}{extra} {{ {body} }} else {{ {last} }})'
        return f'(match {{ {scrutinee} }} {{ {" ".join(f"{p} => {{ {b} }}" for p, b in arms)} _ => {{ {last} }} }})'

    # Statements

    def block(self, ty, depth, scope):
        scope = dict(scope)
        body = [self.statement(depth, scope) for _ in range(self.rng.randrange(0, 3))]
        return f'{{ {" ".join(body)} {self.expr(ty, depth, scope)} }}'

    def statement(self, depth, scope):
        r = self.rng
        kind = r.randrange(13)
        if kind < 3:
            ty = r.choice(COPY + OWNED)
            x = self.name()
            text = f'let mut {x} = {self.expr(ty, depth, scope)};'
            scope[x] = (ty, True)
            return text
        if kind == 3:
            x, y = self.name(), self.name()
            text = f'let ({x}, mut {y}) = {self.expr("(u8, i32)", depth, scope)};'
            scope[x], scope[y] = ('u8', False), ('i32', True)
            return text
        if kind == 4:
            forms = []
            if x := self.pick(scope, 'u8', True):
                forms.append(lambda: f'{x} {r.choice(["^", "&", "|", "+", "-"])}= {self.expr("u8", depth, scope)};')
            if a := self.pick(scope, '[u8; 3]', True):
                forms.append(lambda: f'{a}[{self.expr("u8", depth, scope)} as usize % 3usize] = {self.expr("u8", depth, scope)};')
                forms.append(lambda: f'{a}[1] ^= {self.expr("u8", depth, scope)};')
            if p := self.pick(scope, 'P', True):
                forms.append(lambda: f'{p}.b.0 = {self.expr("u8", depth, scope)};')
            if b := self.pick(scope, 'Box<u8>', True):
                forms.append(lambda: f'*{b} = {self.expr("u8", depth, scope)};')
            return r.choice(forms)() if forms else ''
        if kind == 5:
            i = self.name('i')
            inner = {**scope, i: ('u8', False)}
            stop = f'if {self.expr("bool", 1, inner)} {{ {r.choice(["break", "continue"])}; }}' if r.random() < 0.5 else ''
            body = self.statement(depth - 1, dict(inner)) if depth > 0 else ''
            return f'let mut {i} = 0u8; while {i} < {r.randrange(1, 4)}u8 {{ {i} += 1u8; {stop} {body} }}'
        if kind == 6:
            x, y = self.pick(scope, 'u8', True), None
            others = [n for n, (t, mut) in scope.items() if t == 'u8' and mut and n != x]
            if x and others:
                y = r.choice(others)
                return f'swap(&mut {x}, &mut {y});'
            return ''
        if kind == 7:
            x = self.pick(scope, 'u8', True)
            if not x:
                return ''
            inner = {n: v for n, v in scope.items() if n != x}
            q = self.name('r')
            return f'{{ let {q} = &mut {x}; *{q} ^= {self.expr("u8", depth, inner)}; *{q} = *{q} & 63u8; }}'
        if kind == 9:
            # A closure that changes a variable, which is read again later.
            x = self.pick(scope, 'u8', True)
            if not x:
                return ''
            f, c = self.name('f'), self.name('c')
            inner = {n: v for n, v in scope.items() if n != x}
            body = f'{x} ^= {self.expr("u8", 1, {**inner, c: ("u8", False)})}; {x} ^= {c}; {x}'
            return (f'let mut {f} = |{c}: u8| -> u8 {{ {body} }}; let _ = {f}({self.leaf("u8", {})}); '
                    f'let _ = {f}({self.leaf("u8", {})});')
        if kind == 10:
            # Patterns that bind by reference.
            e, p = self.pick(scope, 'E', True), self.pick(scope, 'P', True)
            a, b = self.name(), self.name()
            forms = []
            if e:
                inner = {n: v for n, v in scope.items() if n != e}
                forms.append(f'match &mut {e} {{ E::B({a}) if *{a} > 1u8 => {{ *{a} ^= {self.expr("u8", 1, inner)}; }} '
                             f'E::C {{ x: {a}, y: {b} }} => {{ *{a} = 4i32; *{b} = !*{b}; }} _ => {{ }} }}')
            if p:
                inner = {n: v for n, v in scope.items() if n != p}
                forms.append(f'let P {{ a: {a}, b: ({b}, _) }} = &mut {p}; *{a} ^= 3u8; *{b} ^= {self.expr("u8", 1, inner)} ^ *{a};')
            return r.choice(forms) if forms else ''
        if kind == 11:
            a, x = self.pick(scope, '[u8; 3]', True), self.pick(scope, 'u8', True)
            if not a or not x:
                return ''
            op = r.choice(['', '^', '|'])
            return f'{a}[{{ {x} ^= 1u8; {x} }} as usize % 3usize] {op}= {{ {x} ^= {self.expr("u8", 0, scope)}; {x} }} ^ {x};'
        if kind == 8:
            return f'if {self.expr("bool", depth, scope)} {{ {self.statement(depth - 1, dict(scope)) if depth > 0 else ""} }}'
        return f'let _ = {self.expr(r.choice(COPY + OWNED), depth, scope)};'

    def function(self, name, params, ty, depth, digest=False):
        scope = {self.name('p'): (t, False) for t in params}
        head = ', '.join(f'{x}: {t}' for x, (t, _) in scope.items())
        body = [] if digest else [self.statement(depth, scope) for _ in range(self.rng.randrange(1, 6))]
        early = f'if {self.expr("bool", 1, scope)} {{ return {self.expr(ty, 1, scope)}; }}' if self.rng.random() < 0.3 else ''
        text = f'pub fn {name}({head})'
        if digest:
            # Something to assign to.
            start = {self.name(): t for t in ['u8', 'u8', '[u8; 3]', 'P', 'E', *self.rng.sample(COPY + OWNED, 2)]}
            first = [f'let mut {x} = {self.leaf(t, {})};' for x, t in start.items()]
            scope = {x: (t, True) for x, t in start.items()}
            body = first + [self.statement(depth, scope) for _ in range(self.rng.randrange(1, 6))]
        else:
            return f'{text} -> {ty} {{ {" ".join(body)} {early} {self.expr(ty, depth, scope)} }}'
        # The result of a case depends on everything the case has computed.
        out = self.name('out')
        total = '0u32'
        for x, (t, _) in [(out, (ty, False)), *scope.items()]:
            total = f'mix({total}, {DIGEST[t].format(x)})'
        return f'{text} -> u32 {{ {" ".join(body)} let {out} = {self.expr(ty, depth, scope)}; {total} }}'


def program(count, seed):
    rng = random.Random(seed)
    g = Gen(rng)
    text = [HEADER]
    for i in range(count):
        if i % 4 == 0:
            params = [rng.choice(COPY + OWNED) for _ in range(rng.randrange(0, 4))]
            ty = rng.choice(COPY + OWNED)
            text.append(g.function(f'help_{i}', params, ty, 2))
            g.functions.append((f'help_{i}', params, ty))
        text.append(g.function(f'case_{i}', [], rng.choice(COPY + OWNED), rng.choice([2, 3]), True))
    return '\n'.join(text) + '\n'


def accepted(directory, text):
    """The program without the functions rustc rejects; a function is one line."""
    dropped = 0
    while True:
        source = directory / 'accepted.rs'
        source.write_text(text)
        done = subprocess.run([*RUSTC, '--cap-lints', 'allow', '--crate-type', 'lib', '--emit', 'metadata',
                               '--error-format', 'short', '--out-dir', directory, source], text=True, capture_output=True)
        if done.returncode == 0:
            return text, dropped
        bad = {int(n) for n in re.findall(r'accepted\.rs:(\d+):\d+: error', done.stderr)}
        if '-v' in sys.argv:
            print(*sorted(set(re.findall(r'error.*', done.stderr)))[:20], sep='\n')
        lines = text.split('\n')
        dropped += len(bad)
        text = '\n'.join(line for i, line in enumerate(lines, 1) if i not in bad)


def main():
    count = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    run(['lake', 'build', 'rustlight'], cwd=LEAN)
    text = program(count, seed)
    with tempfile.TemporaryDirectory() as temporary:
        directory = pathlib.Path(temporary)
        text, dropped = accepted(directory, text)
        source = directory / 'random.rs'
        source.write_text(text)
        names = re.findall(r'fn (case_\d+)', text)
        calls = ''.join(f'println!("{name}\\t{{}}", outcome({name}));\n' for name in names)
        expected = rust(directory, 'main', f'{text}{SHOW}{OUTCOME}fn main() {{ hook();\n{calls}}}')
        found = run([LEAN / '.lake/build/bin/rustlight', source, *names])
    left = dict(line.split('\t') for line in expected.splitlines())
    right = dict(line.split('\t') for line in found.splitlines())
    bad = [n for n in left if left[n] != right.get(n)]
    for n in bad[:10]:
        print(f'{n}: rustc {left[n]!r}, Lean {right.get(n)!r}')
        if '-v' in sys.argv:
            print(next(line for line in text.splitlines() if f'fn {n}(' in line))
    panics = sum(r.startswith('panic') for r in left.values())
    print(f'{len(left)} functions, {panics} of them panic, {len(bad)} differences ({dropped} left out)')
    sys.exit(bool(bad))


if __name__ == '__main__':
    main()
