#!/usr/bin/env python3
"""Compare the aliasing rules with Miri on random unsafe programs.

    python3 tests-lean/random_alias.py [PROGRAMS [SEED [NUMBER]]]

A program has an array, a struct, a cell and a box, and makes raw pointers and
references to them and to their parts from one another, some of them in a struct.
It reads and writes through them in a random order, also in loops and in functions
that get them as arguments, and moves the references and the box, which is a raw pointer
for a part of the time. The box is freed at some point. About a quarter of the programs have undefined
behaviour. Lean has to give the same value, or the same kind of undefined
behaviour. All references are made through raw pointers, so that the borrow
checker has nothing to say. With a NUMBER the text of this program is printed.
"""
from __future__ import annotations

import pathlib
import random
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

from check import LEAN
from memory import MIRI, WORKERS, undefined

HEADER = '''
use std::cell::Cell;
pub struct S { x: i32, y: i32 }
pub struct H<'a> { r: &'a mut i32, k: i32 }
'''
PARTS = {'i32': [('{}', 'i32')], '[i32; 3]': [('({})[0]', 'i32'), ('({})[1]', 'i32'), ('({})[2]', 'i32')],
         'S': [('({}).x', 'i32'), ('({}).y', 'i32')], '[i32]': [('({})[0]', 'i32'), ('({})[1]', 'i32')]}


class Pointer:
    """A variable, or the field `r` of an `H`: `kind` is `*mut`, `*const`, `&mut`, `&`, `Box` or `H`; `index` is
    the element it points to, if it may move."""
    def __init__(self, name, kind, target, index=None, fixed=False):
        self.name, self.kind, self.target, self.index, self.fixed = name, kind, target, index, fixed

    def writable(self):
        return self.kind in ('*mut', '&mut', 'Box', 'H')

    def moves(self):
        return self.kind in ('&mut', 'Box', 'H') and not self.fixed

    def variable(self):
        return self.name.removesuffix('.r')

    def type(self):
        return {'Box': 'Box<i32>', 'H': "H<'_>", '&': '&' + self.target}.get(self.kind) or f'{self.kind} {self.target}'

    def renamed(self, name):
        return Pointer(name + '.r' * (self.kind == 'H'), self.kind, self.target, self.index)

    def raw(self):
        if self.kind[0] == '*':
            return self.name
        return f'(&raw {"mut" if self.writable() else "const"} *{self.name})'


class Program:
    def __init__(self, rng, number):
        self.rng, self.number, self.count, self.functions = rng, number, 0, []

    def fresh(self, prefix):
        self.count += 1
        return f'{prefix}{self.count}'

    def borrow(self, kind, place):
        return {'*mut': f'&raw mut {place}', '*const': f'&raw const {place}', '&mut': f'&mut {place}', '&': f'&{place}'}[kind]

    def derive(self, pool):
        """A pointer made from another one: its expression and what it is."""
        rng = self.rng
        p = rng.choice(pool)
        if p.target == 'Cell<i32>':
            kind = rng.choice(['*mut', '&mut', '&', 'cell'])
            if kind == 'cell':
                return p.name, Pointer('', '&', 'Cell<i32>')
            place = f'*{p.name}.as_ptr()'
            return self.borrow(kind, place), Pointer('', kind, 'i32')
        if p.kind[0] == '*' and p.index is not None and rng.random() < 0.3:
            to = rng.choice([i for i in range(3) if i != p.index])
            step = f'.add({to - p.index})' if to > p.index else f'.sub({p.index - to})'
            return p.name + step, Pointer('', p.kind, 'i32', to)
        kind = rng.choice(['*mut', '*const', '&mut', '&', '&mut'] if p.writable() else ['*const', '&'])
        if rng.random() < 0.05 and kind == '*const' and p.target == 'i32':
            return f'({p.raw() if not p.writable() else "&raw const *" + p.name}).cast_mut()', Pointer('', '*mut', 'i32', p.index)
        if p.target == '[i32]' or rng.random() < 0.6:
            index = rng.randrange(len(PARTS[p.target]))
            text, target = PARTS[p.target][index]
            inside = p.index if p.target == 'i32' else index if p.target == '[i32; 3]' else None
            return self.borrow(kind, text.format('*' + p.raw())), Pointer('', kind, target, inside)
        if p.target == '[i32; 3]' and kind[0] == '&' and rng.random() < 0.3:
            return self.borrow(kind, '*' + p.raw()), Pointer('', kind, '[i32]')
        return self.borrow(kind, '*' + p.raw()), Pointer('', kind, p.target, p.index)

    def access(self, pool, owners):
        rng = self.rng
        if owners and rng.random() < 0.15:
            place, target = rng.choice(owners)
            if target == 'Cell<i32>':
                return f'{place}.set({rng.randrange(9)});' if rng.random() < 0.5 else f't = (t * 3 + {place}.get()) % 1000;'
            place = rng.choice(PARTS[target])[0].format(place).replace(f'({place})', place)
            return f'{place} = {rng.randrange(9)};' if rng.random() < 0.5 else f't = (t * 3 + {place}) % 1000;'
        p = rng.choice(pool)
        if p.target == 'Cell<i32>':
            return f'{p.name}.set({rng.randrange(9)});' if rng.random() < 0.5 else f't = (t * 3 + {p.name}.get()) % 1000;'
        place = rng.choice(PARTS[p.target])[0].format('*' + p.name)
        if p.writable() and rng.random() < 0.45:
            return f'{place} = {rng.randrange(9)};'
        return f't = (t * 3 + {place}) % 1000;'

    def body(self, pool, owners, box, steps, depth):
        """`steps` statements. `box` is the variable that has to free the box, if it is a raw pointer."""
        rng, lines = self.rng, []
        for _ in range(steps):
            r = rng.random()
            moving = [p for p in pool if p.moves()]
            boxes = [p for p in moving if p.kind == 'Box']
            if r < 0.36:
                text, p = self.derive(pool)
                p.name = self.fresh('p')
                lines.append(f'let {"mut " if p.kind[0] == "*" else ""}{p.name}: {p.type()} = {text};')
                pool = pool + [p, p]
            elif r < 0.38 and depth:
                # What is outside of the loop is not moved in it.
                kept = [Pointer(p.name, p.kind, p.target, p.index, True) for p in pool]
                inner, _ = self.body(kept, owners, None, rng.randrange(2, 7), False)
                lines.append(f'for _i in 0..{rng.randrange(2, 5)} {{ {" ".join(inner)} }}')
            elif r < 0.41:
                text, q = self.derive(pool)
                same = [p for p in pool if p.kind[0] == '*' and p.kind == q.kind and p.target == q.target and p.name[0] == 'p'
                        and p.name[1:].isdigit()]
                if same:
                    p = rng.choice(same)
                    lines.append(f'{p.name} = {text};')
                    p.index = q.index
            elif r < 0.45:
                text, p = self.derive(pool)
                if p.kind == '&mut' and p.target == 'i32':
                    p = Pointer('', 'H', 'i32').renamed(self.fresh('h'))
                    lines.append(f'let {p.variable()} = H {{ r: {text}, k: 1 }};')
                    pool = pool + [p, p]
            elif r < 0.50 and moving:
                p = rng.choice(moving)
                q = p.renamed(self.fresh('m'))
                lines.append(f'let {"mut " if p.kind == "Box" else ""}{q.variable()} = {p.variable()};')
                pool = [x for x in pool if x is not p] + [q, q]
            elif r < 0.55 and box:
                p = Pointer(self.fresh('b'), 'Box', 'i32')
                lines.append(f'let mut {p.name}: Box<i32> = Box::from_raw({box});')
                pool, box = pool + [p, p], None
            elif r < 0.57 and boxes and depth:
                p = Pointer(self.fresh('p'), '*mut', 'i32')
                lines.append(f'let mut {p.name}: *mut i32 = Box::into_raw({boxes[0].name});')
                pool, box = [x for x in pool if x is not boxes[0]] + [p, p], p.name
            elif r < 0.67 and depth:
                arguments = [self.derive(pool) for _ in range(rng.randrange(1, 4))]
                given = rng.choice(moving) if moving and rng.random() < 0.3 else None
                if given:
                    pool = [x for x in pool if x is not given]
                    arguments.append((given.variable(), given))
                lines.append(f't = (t * 3 + {self.function([p for _, p in arguments])}({", ".join(a for a, _ in arguments)})) % 1000;')
                if not pool:
                    break
            elif r < 0.69 and (box or boxes) and rng.random() < 0.4:
                lines.append(f'drop(Box::from_raw({box}));' if box else f'drop({boxes[0].name});')
                pool, box = [x for x in pool if x not in boxes], None
                if not pool:
                    break
            else:
                lines.append(self.access(pool, owners))
        return lines, box

    def function(self, pointers):
        name = self.fresh('f')
        pool = [p.renamed(self.fresh('q')) for p in pointers]
        lines, _ = self.body(pool, [], None, self.rng.randrange(1, 7), False)
        params = ', '.join(f'{"mut " if p.kind == "Box" else ""}{p.variable()}: {p.type()}' for p in pool)
        inside = '\n        '.join(lines)
        self.functions.append(f'unsafe fn {name}({params}) -> i32 {{\n    let mut t: i32 = 0;\n    unsafe {{\n        {inside}\n    }}\n    t\n}}\n')
        return name

    def text(self):
        rng = self.rng
        pool = [Pointer('pa', '*mut', '[i32; 3]'), Pointer('ps', '*mut', 'S'), Pointer('pb', '*mut', 'i32'),
                Pointer('pc', '&', 'Cell<i32>')]
        pool = [p for p in pool if rng.random() < 0.6] or pool[:1]
        lines, box = self.body(pool, [('a', '[i32; 3]'), ('s', 'S'), ('c', 'Cell<i32>')], 'pb', rng.randrange(4, 16), True)
        inside = '\n        '.join(lines + ([f'drop(Box::from_raw({box}));'] if box else []))
        main = f'''pub fn case_{self.number}() -> i32 {{
    let mut a: [i32; 3] = [1, 2, 3];
    let mut s: S = S {{ x: 4, y: 5 }};
    let c: Cell<i32> = Cell::new(6);
    let pa: *mut [i32; 3] = &raw mut a;
    let ps: *mut S = &raw mut s;
    let pb: *mut i32 = Box::into_raw(Box::new(7));
    let pc: &Cell<i32> = &c;
    let mut t: i32 = 0;
    unsafe {{
        {inside}
    }}
    (t * 10 + a[0] + a[1] + a[2]) * 10 + s.x + s.y + c.get()
}}
'''
        return HEADER + '\n'.join(self.functions + [main])


def outcomes(directory, number, text):
    """What Lean and what Miri say, and the message of Miri."""
    path = directory / f'case_{number}.rs'
    path.write_text(text)
    program = directory / f'main_{number}.rs'
    program.write_text(text + f'\nfn main() {{ println!("i32 {{}}", case_{number}()); }}\n')
    lean = subprocess.run([LEAN / '.lake/build/bin/rustlight', path, f'case_{number}'], text=True, capture_output=True).stdout
    lean = lean.strip().partition('\t')[2]
    done = subprocess.run([*MIRI, program], text=True, capture_output=True, timeout=60)
    if done.returncode == 0:
        return lean, [done.stdout.strip()], ''
    message, kinds = undefined(done.stderr)
    return lean, [f'ub {k}' for k in kinds], message


def main():
    count = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    rng = random.Random(seed)
    texts = [Program(rng, i).text() for i in range(count)]
    if len(sys.argv) > 3:
        return print(texts[int(sys.argv[3])])
    wrong, undefined_, unclear = 0, 0, 0
    with tempfile.TemporaryDirectory() as directory, ThreadPoolExecutor(WORKERS) as pool:
        directory = pathlib.Path(directory)
        results = pool.map(lambda x: outcomes(directory, *x), enumerate(texts))
        for i, (lean, miri, message) in enumerate(results):
            if not miri:
                unclear += 1
                print(f'case_{i}: not a program for Miri: {message[:600]}')
            elif lean not in miri:
                wrong += 1
                print(f'case_{i}: Miri: {miri[0]}  {message}\n    Lean: {lean}')
            undefined_ += bool(miri) and miri[0].startswith('ub')
    print(f'{count} programs, {undefined_} of them undefined, {wrong} differences, {unclear} left out')
    # If Miri ran nothing, nothing was compared.
    return 1 if wrong or unclear == count else 0


if __name__ == '__main__':
    sys.exit(main())
