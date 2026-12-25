#!/usr/bin/env python3
"""Compare the borrow checker with rustc on random safe programs.

    python3 tests-lean/random_borrow.py [PROGRAMS [SEED [NUMBER]]] [-v]

A program has a function `case_N` and sometimes one more with lifetimes in its
signature. They make references to variables and to their parts, through functions,
methods, structs with lifetimes, closures and the types of the library, and use
them later, in branches and loops; values are moved, assigned and dropped on the
way. Nothing keeps the generator from breaking the rules, so about half of the
programs are wrong.

Each program is compiled by rustc as a crate of its own. Lean has to accept what
rustc accepts, and then get the same value; for the others it has to give the code
of the first error in the source of the function it names. Of errors that begin at
the same place any will do. A program with an error of another kind, about types,
is left out. With a NUMBER the text of this program is printed.
"""
from __future__ import annotations

import json
import pathlib
import random
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

from check import LEAN, OUTCOME, RUSTC, SHOW, run, rust
from memory import WORKERS

# What `rustc_borrowck` finds. A few of its errors have no code.
CODES = set('E0381 E0382 E0384 E0499 E0500 E0501 E0502 E0503 E0505 E0506 E0507 E0508 E0509 E0510 E0515 E0521 E0524 E0594 '
            'E0596 E0597 E0621 E0713 E0716 E0373 lifetime'.split())
WITHOUT_CODE = ('lifetime may not live long enough', 'captured variable cannot escape')

HEADER = '''
use std::cell::{Ref, RefCell, RefMut};
use std::rc::Rc;
pub struct P { x: i32, y: i32, b: Box<i32> }
pub struct R<'a> { r: &'a i32, n: i32 }
pub struct W<'a> { m: &'a mut i32, n: i32 }
pub struct D<'a>(&'a mut i32);
pub struct H { h: Box<i32>, n: i32 }
pub enum E { N, S(Box<i32>), T { u: i32, v: Box<i32> } }
pub enum M<'a> { Z, A(&'a i32), B(&'a mut i32) }
pub struct L { v: i32, next: Option<Box<L>> }
impl<'a> Drop for D<'a> { fn drop(&mut self) { *self.0 = mix(*self.0, 1); } }
impl Drop for H { fn drop(&mut self) { self.n = 0; } }
impl P {
    pub fn total(&self) -> i32 { mix(self.x, mix(self.y, *self.b)) }
    pub fn part(&mut self) -> &mut i32 { &mut self.y }
    pub fn boxed(&self) -> &Box<i32> { &self.b }
    pub fn both(&mut self) -> (&mut i32, &mut Box<i32>) { (&mut self.x, &mut self.b) }
    pub fn set(&mut self, v: i32) { self.x = v; }
    pub fn open(self) -> Box<i32> { self.b }
}
impl<'a> R<'a> {
    pub fn value(&self) -> &'a i32 { self.r }
    pub fn own(&self) -> &i32 { &self.n }
    pub fn turn(&mut self, r: &'a i32) { self.r = r; }
}
impl<'a> W<'a> {
    pub fn get(&mut self) -> &mut i32 { &mut *self.m }
    pub fn open(self) -> &'a mut i32 { self.m }
    pub fn read(&self) -> i32 { *self.m }
}
pub fn mix(a: i32, b: i32) -> i32 { (a % 997 * 31 + b % 997) % 997 }
pub fn get(r: &i32) -> i32 { *r }
pub fn set(r: &mut i32, x: i32) { *r = x; }
pub fn two(r: &mut i32, s: &mut i32) { *r = mix(*r, *s); }
pub fn copy(r: &mut i32, s: &i32) { *r = *s; }
pub fn take(b: Box<i32>) -> i32 { *b }
pub fn pick<'a>(r: &'a i32, s: &'a i32) -> &'a i32 { if *r > *s { r } else { s } }
pub fn first<'a, 'b>(r: &'a i32, _s: &'b i32) -> &'a i32 { r }
pub fn same(r: &mut i32) -> &mut i32 { r }
pub fn id<T>(x: T) -> T { x }
pub fn keep<'a>(v: &mut Vec<&'a i32>, r: &'a i32) { v.push(r); }
pub fn turn<'a>(p: &mut &'a i32, r: &'a i32) { *p = r; }
pub fn head(s: &mut [i32]) -> &mut i32 { &mut s[0] }
pub fn call(f: &dyn Fn(i32) -> i32, x: i32) -> i32 { f(x) }
pub fn last(mut l: &mut L) -> &mut i32 {
    while l.next.is_some() { l = l.next.as_mut().unwrap(); }
    &mut l.v
}
'''

# The types of variables, and how often they are chosen.
TYPES = {
    'i32': 9, '&i32': 9, '&mut i32': 10, 'Box<i32>': 6, 'P': 5, '&P': 2, '&mut P': 5, 'R': 3, '&R': 1, '&mut R': 1, 'W': 3,
    '&mut W': 1, 'D': 2, 'H': 2, 'E': 2, '&E': 1, '&mut E': 2, 'M': 3, '&mut M': 1, 'L': 1, '&mut L': 2, '[i32; 3]': 2,
    '&mut [i32; 3]': 1, '&mut [i32]': 2, '(Box<i32>, i32)': 2, '(&i32, &mut i32)': 2, 'Option<&i32>': 2, 'Option<&mut i32>': 2,
    'Option<Box<i32>>': 1, 'Vec<i32>': 3, '&mut Vec<i32>': 1, 'Vec<&i32>': 3, 'Vec<Box<i32>>': 2, 'Rc<P>': 1, 'RefCell<i32>': 2,
    'RefMut<i32>': 2, 'Ref<i32>': 1, 'Rc<RefCell<i32>>': 1, '&mut &i32': 2, '&mut &mut i32': 2, '&Box<i32>': 1, '&mut Box<i32>': 2,
    'Box<P>': 1, '[Box<i32>; 3]': 1, '(Option<i32>, Box<i32>)': 1,
}
# What a function begins with.
OWNED = ['i32', 'i32', 'Box<i32>', 'P', 'P', 'Vec<i32>', '[i32; 3]', 'L', 'E', '(Box<i32>, i32)', 'RefCell<i32>', 'Vec<Box<i32>>']
# The fields and elements of a type.
PARTS = {
    'P': [('.x', 'i32'), ('.y', 'i32'), ('.b', 'Box<i32>')], 'R': [('.r', '&i32'), ('.n', 'i32')],
    'W': [('.m', '&mut i32'), ('.n', 'i32')], 'D': [('.0', '&mut i32')], 'H': [('.h', 'Box<i32>'), ('.n', 'i32')],
    'L': [('.v', 'i32')], '[i32; 3]': [('[0]', 'i32'), ('[1]', 'i32')], '[i32]': [('[0]', 'i32'), ('[1]', 'i32')],
    '(Box<i32>, i32)': [('.0', 'Box<i32>'), ('.1', 'i32')], '(&i32, &mut i32)': [('.0', '&i32'), ('.1', '&mut i32')],
    'Vec<i32>': [('[0]', 'i32'), ('[1]', 'i32')], 'Vec<&i32>': [('[0]', '&i32')], 'Vec<Box<i32>>': [('[0]', 'Box<i32>')],
    '[Box<i32>; 3]': [('[0]', 'Box<i32>'), ('[2]', 'Box<i32>')], '[Box<i32>; 2]': [('[1]', 'Box<i32>')],
    '(Option<i32>, Box<i32>)': [('.1', 'Box<i32>')],
}
# Functions: the call, the types of the arguments, the result. `{0}.` stands for a method.
FUNCTIONS = [
    ('get({0})', ['&i32'], 'i32'), ('mix({0}, {1})', ['i32', 'i32'], 'i32'), ('take({0})', ['Box<i32>'], 'i32'),
    ('pick({0}, {1})', ['&i32', '&i32'], '&i32'), ('first({0}, {1})', ['&i32', '&i32'], '&i32'),
    ('same({0})', ['&mut i32'], '&mut i32'), ('head({0})', ['&mut [i32]'], '&mut i32'), ('last({0})', ['&mut L'], '&mut i32'),
    ('{0}.total()', ['&P'], 'i32'), ('{0}.part()', ['&mut P'], '&mut i32'), ('{0}.boxed()', ['&P'], '&Box<i32>'),
    ('{0}.open()', ['P'], 'Box<i32>'), ('{0}.value()', ['&R'], '&i32'), ('{0}.own()', ['&R'], '&i32'),
    ('{0}.get()', ['&mut W'], '&mut i32'), ('{0}.open()', ['W'], '&mut i32'), ('{0}.read()', ['&W'], 'i32'),
    ('{0}.borrow()', ['&RefCell<i32>'], 'Ref<i32>'), ('{0}.borrow_mut()', ['&RefCell<i32>'], 'RefMut<i32>'),
    ('*{0}.borrow()', ['&RefCell<i32>'], 'i32'), ('{0}.replace({1})', ['&RefCell<i32>', 'i32'], 'i32'),
    ('{0}.get_mut()', ['&mut RefCell<i32>'], '&mut i32'), ('Rc::clone({0})', ['&Rc<P>'], 'Rc<P>'),
    ('{0}.clone()', ['&Rc<RefCell<i32>>'], 'Rc<RefCell<i32>>'), ('{0}.pop().unwrap()', ['&mut Vec<Box<i32>>'], 'Box<i32>'),
    ('{0}.pop().unwrap()', ['&mut Vec<&i32>'], '&i32'), ('({0}.len() as i32)', ['&Vec<i32>'], 'i32'),
    ('{0}.as_mut().unwrap()', ['&mut Option<Box<i32>>'], '&mut Box<i32>'), ('{0}.unwrap()', ['Option<&mut i32>'], '&mut i32'),
    ('{0}.take()', ['&mut Option<&mut i32>'], 'Option<&mut i32>'), ('{0}.first()', ['&Vec<i32>'], 'Option<&i32>'),
    ('{0}.get_mut(1)', ['&mut Vec<i32>'], 'Option<&mut i32>'), ('std::mem::replace({0}, {1})', ['&mut Box<i32>', 'Box<i32>'], 'Box<i32>'),
    ('std::mem::replace({0}, {1})', ['&mut i32', 'i32'], 'i32'), ('{0}.both()', ['&mut P'], '(&mut i32, &mut Box<i32>)'),
]
# Those without a result.
ACTIONS = [
    ('set({0}, {1})', ['&mut i32', 'i32']), ('two({0}, {1})', ['&mut i32', '&mut i32']), ('copy({0}, {1})', ['&mut i32', '&i32']),
    ('keep({0}, {1})', ['&mut Vec<&i32>', '&i32']), ('{0}.push({1})', ['&mut Vec<&i32>', '&i32']),
    ('turn({0}, {1})', ['&mut &i32', '&i32']), ('{0}.turn({1})', ['&mut R', '&i32']), ('{0}.set({1})', ['&mut P', 'i32']),
    ('{0}.push({1})', ['&mut Vec<i32>', 'i32']), ('{0}.push({1})', ['&mut Vec<Box<i32>>', 'Box<i32>']),
    ('std::mem::swap({0}, {1})', ['&mut i32', '&mut i32']), ('std::mem::swap({0}, {1})', ['&mut &mut i32', '&mut &mut i32']),
]
# Enums: the patterns, with the types of their variables.
VARIANTS = {
    'E': [('E::S({0})', ['Box<i32>']), ('E::T {{ u: {0}, v: {1} }}', ['i32', 'Box<i32>'])],
    'M': [('M::A({0})', ['&i32']), ('M::B({0})', ['&mut i32'])],
    'Option<&i32>': [('Some({0})', ['&i32'])], 'Option<&mut i32>': [('Some({0})', ['&mut i32'])],
    'Option<Box<i32>>': [('Some({0})', ['Box<i32>'])], 'L': [('L {{ v: {0}, next: Some({1}) }}', ['i32', 'Box<L>'])],
}
# The patterns that always fit.
PATTERNS = {
    'P': ('P {{ x: {0}, y: _, b: {1} }}', ['i32', 'Box<i32>']), '(Box<i32>, i32)': ('({0}, {1})', ['Box<i32>', 'i32']),
    '(&i32, &mut i32)': ('({0}, {1})', ['&i32', '&mut i32']), '[i32; 3]': ('[{0}, _, {1}]', ['i32', 'i32']),
    'R': ('R {{ r: {0}, .. }}', ['&i32']), 'W': ('W {{ m: {0}, n: {1} }}', ['&mut i32', 'i32']),
}
# The patterns that take only some parts; the variable keeps the others.
PIECES = {
    'P': [('P {{ x: {0}, .. }}', ['i32']), ('P {{ b: {0}, .. }}', ['Box<i32>']), ('P {{ .. }}', [])],
    '(Box<i32>, i32)': [('({0}, _)', ['Box<i32>']), ('(_, {0})', ['i32']), ('(_, _)', [])],
    '[Box<i32>; 3]': [('[{0}, ..]', ['Box<i32>']), ('[.., {0}]', ['Box<i32>']), ('[_, {0}, _]', ['Box<i32>']),
                      ('[_, {0} @ ..]', ['[Box<i32>; 2]']), ('[{0} @ .., _]', ['[Box<i32>; 2]']), ('[_, _, _]', [])],
    '(Option<i32>, Box<i32>)': [('(_, {0})', ['Box<i32>']), ('(_, _)', []), ('(Some({0}), _)', ['i32']), ('(None, {0})', ['Box<i32>'])],
}
BORROWED = re.compile(r'&|\b[RWDM]\b')
WITH_LIFETIME = re.compile(r'\b([RWDM])\b')


def pointee(ty):
    """What a pointer leads to, and what may be done there: move, write or only read."""
    if ty.startswith('&mut '):
        return ty[5:], 'write'
    if ty.startswith('&'):
        return ty[1:], 'read'
    for name, access in ('Box', 'move'), ('Rc', 'read'), ('Ref', 'read'), ('RefMut', 'write'):
        if ty.startswith(name + '<'):
            return ty[len(name) + 1:-1], access
    return None


def is_copy(ty):
    return ty == 'i32' or ty.startswith('&') and not ty.startswith('&mut ')


class Var:
    def __init__(self, name, ty):
        self.name, self.ty, self.changed, self.gone = name, ty, False, False


class Gen:
    def __init__(self, rng, number):
        self.rng, self.number, self.count = rng, number, 0
        self.functions = []  # text
        self.known = []  # call, types of the arguments, result
        self.start('i32')

    def start(self, result):
        """A new function."""
        self.vars, self.scope, self.result, self.closures, self.returning = [], [], result, 0, False

    def fresh(self, ty, shadow=False):
        """A new variable, sometimes with the name of an old one, and the pattern for it."""
        self.count += 1
        names = [v.name for v in self.scope if v.ty != 'closure']
        name = self.rng.choice(names) if shadow and names and self.rng.random() < 0.08 else f'v{self.count}'
        var = Var(name, ty)
        self.vars.append(var)
        return var, f'\0{len(self.vars) - 1}\0{name}'

    def finish(self, text):
        """Nearly every variable that is changed is `mut`, and some others."""
        return re.sub('\0(\\d+)\0', lambda m: 'mut ' if self.rng.random() < (0.97 if self.vars[int(m[1])].changed else 0.1)
                      else '', text)

    def careful(self, chance=0.93):
        return self.rng.random() < chance

    def visible(self):
        """The variables that no other one hides."""
        return [v for i, v in enumerate(self.scope) if all(v.name != w.name for w in self.scope[i + 1:])]

    # Places.

    def places(self, wanted, use):
        """The places of one of the types, with their variables. `use` is `read`, `write` or `move`."""
        found = []
        for age, var in enumerate(reversed(self.visible())):
            if var.ty == 'closure' or var.gone and self.careful():
                continue
            todo = [(var.name, var.ty, 'move')]
            for text, ty, access in todo:
                if ty in wanted and (access == 'move' or access == use or use == 'read' or not self.careful(0.98)):
                    found.append((text, var, 3.0 / (age + 2) if '.' in text or '[' in text else 6.0 / (age + 2), ty))
                if len(text) > 12:
                    continue
                down = pointee(ty)
                if down:
                    todo.append(('*' + text, down[0], min(access, down[1], key=('read', 'write', 'move').index)))
                if text[0] == '*':
                    continue
                inner, below = ty, access
                while pointee(inner):
                    inner, more = pointee(inner)
                    below = min(below, more, key=('read', 'write', 'move').index)
                for part, u in PARTS.get(inner, []):
                    limit = 'write' if part[0] == '[' and (inner[0] != '[' or u != 'i32') else 'move'
                    if not (pointee(ty) and part[0] == '.' and ty.startswith('Ref')):
                        todo.append((text + part, u, min(below, limit, key=('read', 'write', 'move').index)))
        return found

    def place(self, wanted, use):
        found = self.places(wanted, use)
        if not found:
            return None
        if self.returning and self.careful():
            # What belongs to the function cannot be lent to the caller.
            found = [f for f in found if BORROWED.search(f[1].ty)] or found
        text, var, _, ty = self.rng.choices(found, [w for _, _, w, _ in found])[0]
        if use == 'write' and '*' not in text:
            var.changed = True
        elif use == 'write' and var.ty.startswith(('Box', 'RefMut')):
            var.changed = True
        if use == 'move' and not is_copy(ty):
            var.gone = True
        return text, ty

    # Expressions.

    def simple(self, ty):
        """A value that needs nothing."""
        n = self.rng.randrange(1, 9)
        down = pointee(ty)
        if ty[0] == '&':
            m = '&mut ' if ty.startswith('&mut ') else '&'
            return f'{m}[1, 2, {n}]' if down[0] == '[i32]' else m + self.simple(down[0])
        if ty == 'Ref<i32>' or ty == 'RefMut<i32>':
            return None
        if down:
            return f'{ty.split("<")[0]}::new({self.simple(down[0])})'
        return {
            'i32': str(n), 'P': f'P {{ x: {n}, y: 2, b: Box::new(3) }}', 'H': f'H {{ h: Box::new({n}), n: 1 }}',
            'E': f'E::S(Box::new({n}))', 'L': f'L {{ v: {n}, next: Some(Box::new(L {{ v: 2, next: None }})) }}', 'M': 'M::Z',
            '[i32; 3]': f'[1, {n}, 3]', 'RefCell<i32>': f'RefCell::new({n})', 'Vec<i32>': f'vec![1, {n}]',
            'Vec<&i32>': f'vec![&{n}]', 'Vec<Box<i32>>': f'vec![Box::new({n})]', '(Box<i32>, i32)': f'(Box::new({n}), 1)',
            '(&i32, &mut i32)': f'(&{n}, &mut 2)', 'Option<&i32>': 'None::<&i32>', 'Option<&mut i32>': 'None::<&mut i32>',
            '[Box<i32>; 3]': f'[Box::new({n}), Box::new(1), Box::new(2)]', '(Option<i32>, Box<i32>)': f'(Some({n}), Box::new(1))',
            'Option<Box<i32>>': f'Some(Box::new({n}))', 'R': f'R {{ r: &{n}, n: 1 }}', 'W': f'W {{ m: &mut {n}, n: 1 }}',
            'D': f'D(&mut {n})',
        }.get(ty)

    def made(self, ty, depth):
        """A value with parts that are expressions."""
        e = lambda t: self.expr(t, depth - 1)
        inside = re.fullmatch(r'(Option|Vec|Box|Rc|RefCell)<(.*)>', ty)
        if inside:
            name, u = inside.groups()
            return {'Option': f'Some({e(u)})', 'Vec': f'vec![{e(u)}, {e(u)}]' if self.rng.random() < 0.6 else f'vec![{e(u)}]'}.get(
                name, f'{name}::new({e(u)})')
        make = {
            'P': lambda: f'P {{ x: {e("i32")}, y: 1, b: {e("Box<i32>")} }}', 'R': lambda: f'R {{ r: {e("&i32")}, n: {e("i32")} }}',
            'W': lambda: f'W {{ m: {e("&mut i32")}, n: {e("i32")} }}', 'D': lambda: f'D({e("&mut i32")})',
            'H': lambda: f'H {{ h: {e("Box<i32>")}, n: 1 }}',
            'E': lambda: self.rng.choice([f'E::S({e("Box<i32>")})', 'E::N', f'E::T {{ u: {e("i32")}, v: {e("Box<i32>")} }}']),
            'M': lambda: f'M::A({e("&i32")})' if self.rng.random() < 0.4 else f'M::B({e("&mut i32")})',
            '[i32; 3]': lambda: f'[{e("i32")}, {e("i32")}, 3]', '(Box<i32>, i32)': lambda: f'({e("Box<i32>")}, {e("i32")})',
            '(&i32, &mut i32)': lambda: f'({e("&i32")}, {e("&mut i32")})',
            '[Box<i32>; 3]': lambda: f'[{e("Box<i32>")}, Box::new(1), {e("Box<i32>")}]',
            '(Option<i32>, Box<i32>)': lambda: f'(Some({e("i32")}), {e("Box<i32>")})',
        }.get(ty)
        return make() if make else None

    def called(self, ty, depth):
        """The call of a function with this result."""
        rng = self.rng
        closures = [v for v in self.scope if v.ty == 'closure']
        if ty == 'i32' and closures and rng.random() < 0.5:
            f, x = rng.choice(closures).name, self.expr('i32', depth - 1)
            return f'call(&{f}, {x})' if rng.random() < 0.05 else f'{f}({x})'
        known = [f for f in FUNCTIONS + 3 * self.known if f[2] == ty]
        if rng.random() < 0.07:
            known = [('id({0})', [ty], ty)]
        return self.call(*rng.choice(known)[:2], depth) if known else None

    def call(self, text, types, depth):
        args = []
        for i, ty in enumerate(types):
            if i == 0 and text.startswith(('{0}.', '*{0}.', '({0}.')):
                arg = self.receiver(ty)
                if not arg:
                    return None
            else:
                arg = self.expr(ty, depth - 1)
            args.append(arg)
        return text.format(*args)

    def receiver(self, ty):
        """The place in front of the point of a method."""
        if ty[0] != '&':
            found = self.place([ty], 'move')
        else:
            u = pointee(ty)[0]
            mut = ty.startswith('&mut ')
            found = self.place([u, f'&mut {u}'] if mut else [u, f'&{u}', f'&mut {u}', f'Rc<{u}>'], 'write' if mut else 'read')
        if not found:
            return None
        return f'({found[0]})' if found[0][0] == '*' else found[0]

    def expr(self, ty, depth):
        rng = self.rng
        kind = rng.random()
        if kind < (0.3 if ty[0] == '&' else 0.5) or depth <= 0 and kind < 0.7:
            found = self.place([ty], 'read' if is_copy(ty) else 'move')
            if found:
                return found[0]
        if ty[0] == '&' and kind < 0.88:
            mut = ty.startswith('&mut ')
            if ty == '&mut [i32]':
                found = self.place(['Vec<i32>', '[i32; 3]'], 'write')
                if found and found[0][0] != '*':
                    return f'&mut {found[0]}[{rng.choice(["..", "1..", "..2"])}]'
            else:
                found = self.place([pointee(ty)[0]], 'write' if mut else 'read')
                if found:
                    return ('&mut ' if mut else '&') + found[0]
        if depth > 0 and kind > 0.96:
            return f'if {self.condition()} {{ {self.expr(ty, depth - 1)} }} else {{ {self.expr(ty, depth - 1)} }}'
        if depth > 0:
            made = self.made(ty, depth) if rng.random() < 0.5 else self.called(ty, depth)
            if made:
                return made
        simple = self.simple(ty)
        if simple:
            return simple
        return self.called(ty, depth) or f'RefCell::new(1).{"borrow_mut" if "Mut" in ty else "borrow"}()'

    def condition(self):
        rng = self.rng
        x = self.expr('i32', 0 if rng.random() < 0.7 else 1)
        return rng.choice([f'{x} > 2', f'{x} < 3', f'{x} % 2 == 0', f'get(&{x}) > 1 && {self.expr("i32", 0)} < 9'])

    # Statements: lists of lines.

    def let(self, ty, value):
        """The variable is there after its value."""
        var, pattern = self.fresh(ty, True)
        plain = not WITH_LIFETIME.search(ty) and not ty.startswith('Ref') and 'closure' not in ty
        note = f': {ty}' if plain and self.rng.random() < 0.15 else ''
        self.scope.append(var)
        return [f'let {pattern}{note} = {value};']

    def block(self, size, depth, loop=False, before=()):
        """The lines of a block, whose variables end with it."""
        outer = self.scope
        self.scope = outer + list(before)
        lines = [line for _ in range(self.rng.randrange(1, size + 1)) for line in self.statement(depth, loop)]
        self.scope = outer
        return ['    ' + line for line in lines]

    def note(self, value):
        """The value matters for the result."""
        return [f'mix(1, {value});' if self.closures else f't = mix(t, {value});']

    def leave(self, loop):
        """A jump, or nothing."""
        r = self.rng.random()
        if loop and r < 0.35:
            return ['    ' + self.rng.choice(['break;', 'break;', 'continue;'])]
        if not self.closures and r < 0.5:
            self.returning = self.result != 'i32'
            value = self.expr(self.result, 1)
            self.returning = False
            return [f'    return {value};']
        return []

    def statement(self, depth, loop):
        rng = self.rng
        kinds = {'let': 8, 'assign': 6, 'add': 2, 'note': 4, 'action': 4, 'drop': 1.5, 'late': 1, 'pattern': 1, 'pieces': 2}
        if depth > 0:
            kinds.update({'if': 2, 'loop': 2, 'match': 3, 'block': 1, 'closure': 0 if self.closures else 2, 'walk': 0.4})
        return getattr(self, 's_' + rng.choices(list(kinds), kinds.values())[0])(depth, loop)

    def s_let(self, depth, loop):
        ty = self.rng.choices(list(TYPES), TYPES.values())[0]
        return self.let(ty, self.expr(ty, 2))

    def s_assign(self, depth, loop):
        ty = self.rng.choice(['i32', 'i32', '&i32', '&i32', '&mut i32', '&mut i32', 'Box<i32>', 'P', 'R', 'W', '&mut P', 'M', 'E',
                              '&mut L', 'Option<&mut i32>', 'D', 'H'])
        value = self.expr(ty, 2)
        found = self.places([ty], 'write')
        if not found:
            return self.s_note(depth, loop)
        text, var, _, _ = self.rng.choice(found)
        if text == var.name:
            var.gone = False
        if text[0] != '*' or var.ty.startswith(('Box', 'RefMut')):
            var.changed = True
        return [f'{text} = {value};']

    def s_add(self, depth, loop):
        found = self.place(['i32'], 'write')
        return [f'{found[0]} += {self.expr("i32", 1)};'] if found else self.s_note(depth, loop)

    def s_note(self, depth, loop):
        return self.note(self.expr('i32', 2))

    def s_action(self, depth, loop):
        text = self.call(*self.rng.choice(ACTIONS), 2)
        return [text + ';'] if text else self.s_note(depth, loop)

    def s_drop(self, depth, loop):
        moved = [v for v in self.visible() if v.ty != 'closure' and not is_copy(v.ty) and not v.gone]
        if not moved:
            return self.s_note(depth, loop)
        var = self.rng.choice(moved)
        var.gone = True
        return [f'drop({var.name});']

    def s_late(self, depth, loop):
        """A variable that gets its value later, perhaps not in every case."""
        ty = self.rng.choice(['i32', '&i32', '&mut i32', 'Box<i32>', '&mut P'])
        var, pattern = self.fresh(ty)
        a, b = self.expr(ty, 1), self.expr(ty, 1)
        lines = self.rng.choice([
            [f'if {self.condition()} {{ {var.name} = {a}; }} else {{ {var.name} = {b}; }}'], [f'{var.name} = {a};'],
            [f'if {self.condition()} {{ {var.name} = {a}; }}'],
            [f'if {self.condition()} {{ {var.name} = {a}; }} else {{ return {self.expr(self.result, 0)}; }}']
            if not self.closures else [f'{var.name} = {a};']])
        self.scope.append(var)
        return [f'let {pattern}: {ty};'] + lines

    def s_pattern(self, depth, loop):
        ty = self.rng.choice(list(PATTERNS))
        text, types = PATTERNS[ty]
        value, bound = self.matched(ty, types)
        made = [self.fresh(t) for t in bound]
        self.scope += [v for v, _ in made]
        # The variables of a pattern that goes through a reference cannot be `mut`.
        names = [p if bound == types else v.name for v, p in made]
        return [f'let {text.format(*names)} = {value};']

    def s_pieces(self, depth, loop):
        """Some parts of a variable, which may already be without others or without any value.
        A closure captures only these parts, but in Lean the whole variable; so it does not take any."""
        rng = self.rng
        self.whole = True
        if rng.random() < 0.15:
            found = self.place([ty for ty in TYPES if not pointee(ty)], 'read')
            return [f'let _ = {found[0]};'] if found and '*' not in found[0] else self.s_note(depth, loop)
        lines, known = [], [v for v in self.visible() if v.ty in PIECES]
        if not known or rng.random() < 0.3:
            ty = rng.choice(list(PIECES))
            if rng.random() < 0.1:
                var, pattern = self.fresh(ty)
                lines, var.gone = [f'let {pattern}: {ty};'], True
                self.scope.append(var)
            else:
                lines = self.let(ty, self.expr(ty, 1))
            known = [self.scope[-1]]
        var = rng.choice(known)
        if rng.random() < 0.1:
            return [*lines, f'let _ = {var.name};']
        text, types = rng.choice([(p, ts) for p, ts in PIECES[var.ty] if not self.closures or all(map(is_copy, ts))])
        made = [self.fresh(t) for t in types]
        text = text.format(*(p for _, p in made))
        names = [v for v, _ in made]
        var.gone = var.gone or any(not is_copy(t) for t in types)
        fails = 'Some' in text or 'None' in text
        if depth <= 0 or not fails and rng.random() < 0.6:
            if fails:
                return [*lines, f'if let {text} = {var.name} {{ {" ".join(self.block(1, 0, loop, names)).strip()} }}']
            self.scope += names
            return [*lines, f'let {text} = {var.name};']
        body = self.block(2, depth - 1, loop, names)
        if fails and rng.random() < 0.3:
            return [*lines, f'if let {text} = {var.name} {{', *body, '}']
        other = ('_' if rng.random() < 0.5 else '(None, _)' if 'Some' in text else '(Some(_), _)') if fails else None
        arms = [(text, body)] + ([(other, self.block(1, depth - 1, loop))] if other else [])
        return [*lines, f'match {var.name} {{',
                *(line for pattern, b in arms for line in (f'    {pattern} => {{', *('    ' + x for x in b), '    }')), '}']

    def matched(self, ty, types):
        """What is matched, as a value or through a reference, and the types of the variables."""
        mode = self.rng.choice(['', '&', '&mut ', '&mut '])
        if mode:
            return self.expr(mode + ty, 1), [mode + t for t in types]
        return self.expr(ty, 1), types

    def s_match(self, depth, loop):
        rng = self.rng
        ty = rng.choice([t for t in VARIANTS if t != 'L'])
        value, _ = self.matched(ty, [])
        mode = '&mut ' if value.startswith('&mut ') else '&' if value.startswith('&') else ''
        named = next((v.ty for v in reversed(self.scope) if v.name == value), '')
        mode = mode or ('&mut ' if named.startswith('&mut ') else '&' if named.startswith('&') else '')
        if any(c in value for c in '(*{') and not mode:
            # Only what can be read off the text.
            value = self.simple(ty)
        value = f'({value})' if '{' in value else value
        arms = []
        for text, types in VARIANTS[ty]:
            made = [self.fresh(mode + t) for t in types]
            guard = ''
            if rng.random() < 0.2:
                outer, self.scope = self.scope, self.scope + [v for v, _ in made]
                guard = f' if {self.condition()}'
                self.scope = outer
            names = [v.name if mode else p for v, p in made]
            arms.append((text.format(*names) + guard, self.block(2, depth - 1, loop, [v for v, _ in made])))
        if len(arms) == 1 and ' if ' not in arms[0][0] and rng.random() < 0.6:
            other = [f'}} else {{', *self.block(1, depth - 1, loop)] if rng.random() < 0.4 else []
            return [f'if let {arms[0][0]} = {value} {{', *arms[0][1], *other, '}']
        lines = [line for pattern, body in arms for line in (f'    {pattern} => {{', *('    ' + x for x in body), '    }')]
        return [f'match {value} {{', *lines, '    _ => {', *('    ' + x for x in self.block(1, depth - 1, loop)), '    }', '}']

    def s_if(self, depth, loop):
        head = f'if {self.condition()} {{'
        body = self.block(2, depth - 1, loop) + self.leave(loop)
        if self.rng.random() < 0.5:
            return [head, *body, '}']
        return [head, *body, '} else {', *self.block(2, depth - 1, loop), '}']

    def s_loop(self, depth, loop):
        rng = self.rng
        self.count += 1
        k = f'k{self.count}'
        kind = rng.randrange(3)
        if kind == 0:
            return [f'for {k} in 0..{rng.randrange(1, 4)} {{', *self.block(3, depth - 1, True), '}']
        step = [f'    {k} += 1;']
        if kind == 1:
            return [f'let mut {k} = 0;', f'while {k} < {rng.randrange(1, 4)} {{', *step, *self.block(3, depth - 1, True), '}']
        # Now and then the end is in the middle.
        end = [f'    if {k} > {rng.randrange(1, 3)} {{', *('    ' + x for x in self.leave(True) if 'continue' not in x),
               '        break;', '    }']
        return [f'let mut {k} = 0;', 'loop {', *step, *self.block(2, depth - 1), *end,
                *(self.block(1, depth - 1, True) if rng.random() < 0.5 else []), '}']

    def s_walk(self, depth, loop):
        """The way down a list."""
        source = self.expr('&mut L', 1)
        var, _ = self.fresh('&mut L')
        self.count += 1
        k = f'k{self.count}'
        self.scope.append(var)
        name = var.name
        return self.rng.choice([
            [f'let mut {name}: &mut L = {source};', f'while let Some({k}) = &mut {name}.next {{', f'    {name} = {k};', '}'],
            [f'let mut {name}: &mut L = {source};', 'loop {', f'    {name}.v += 1;', f'    match {name}.next.as_mut() {{',
             f'        Some({k}) => {name} = {k},', '        None => break,', '    }', '}'],
            [f'let {name}: &mut L = {source};', f'if let Some({k}) = &mut {name}.next {{', f'    {k}.v += 1;', '} else {',
             f'    {name}.next = Some(Box::new({self.simple("L")}));', '}']])

    def s_block(self, depth, loop):
        return ['{', *self.block(3, depth - 1, loop), '}']

    def s_closure(self, depth, loop):
        self.count += 1
        x = Var(f'x{self.count}', 'i32')
        outer = self.scope
        self.closures += 1
        self.whole = False
        self.scope = outer + [x]
        lines = [line for _ in range(self.rng.randrange(0, 3)) for line in self.statement(0, False)]
        value = self.expr('i32', 1)
        self.closures -= 1
        self.scope = outer
        var, pattern = self.fresh('closure')
        var.changed = True
        self.scope.append(var)
        move = 'move ' if self.rng.random() < 0.25 and not self.whole else ''
        body = f'{{ {" ".join(lines)} {value} }}' if lines else value
        return [f'let {pattern} = {move}|{x.name}: i32| {body};']

    # Functions.

    def helper(self):
        """A function whose parameters are references with lifetimes."""
        rng = self.rng
        name = f'help_{self.number}'
        types = [rng.choice(['&i32', '&mut i32', '&mut P', '&P', 'R', 'W', '&mut R', '&mut Vec<&i32>', '&mut &i32', 'Box<i32>', 'i32',
                             '&mut L', '&mut [i32]', '&mut E', 'P', '&mut Option<Box<i32>>'])
                 for _ in range(rng.randrange(1, 4))]
        self.start('i32')
        params = []
        for ty in types:
            var, pattern = self.fresh(ty)
            params.append(f'{pattern}: {self.with_lifetimes(ty, 0.75)}')
            self.scope.append(var)
        # Mostly something that can come from the parameters.
        results = ['i32', '&i32', '&i32', '&mut i32', '&mut i32', 'R', 'W', '&mut P', '&Box<i32>']
        lent = {ty for v in self.scope if BORROWED.search(v.ty) for ty in ('i32', 'P', 'Box<i32>') if self.places([ty], 'read')}
        likely = [ty for ty in results if (pointee(ty) or 'i32')[0] in lent or ty == 'i32']
        result = self.result = rng.choice(likely if self.careful() else results)
        body = self.body(rng.randrange(0, 4))
        bound = rng.choice(["'a, 'b", "'a, 'b", "'a, 'b: 'a"])
        head = f'pub fn {name}<{bound}>({", ".join(params)}) -> {self.with_lifetimes(result, 1)}'
        self.functions.append(self.finish(f'{head} {{\n{body}\n}}\n'))
        self.known.append((f'{name}({", ".join(f"{{{i}}}" for i in range(len(types)))})', types, result))

    def with_lifetimes(self, ty, chance):
        a = lambda: self.rng.choice(["'a", "'a", "'b"])
        ty = re.sub('&', lambda m: f'&{a()} ' if self.rng.random() < chance else '&', ty)
        return WITH_LIFETIME.sub(lambda m: f'{m[1]}<{a()}>', ty)

    def body(self, size, wanted=()):
        """A function body, with a call of each of the functions `wanted`."""
        lines = ['let mut t: i32 = 0;']
        for ty in self.rng.sample(OWNED, self.rng.randrange(1, 4)):
            lines += self.let(ty, self.simple(ty))
        lines += [line for _ in range(size) for line in self.statement(2, False)]
        lines += [self.call(text, types, 1) + ';' for text, types, _ in wanted if text.split('(')[0] not in '\n'.join(lines)]
        # What was made may be used in the end.
        for _ in range(self.rng.randrange(0, 4)):
            lines += self.note(self.expr('i32', 0))
        self.returning = self.result != 'i32'
        value = self.expr(self.result, 1)
        self.returning = False
        return '\n'.join('    ' + line for line in lines + [f'mix(t, {value})' if self.result == 'i32' else value])

    def text(self):
        if self.rng.random() < 0.4:
            self.helper()
        self.start('i32')
        body = self.body(self.rng.randrange(2, 8), self.known)
        self.functions.append(self.finish(f'pub fn case_{self.number}() -> i32 {{\n{body}\n}}\n'))
        return '\n'.join(self.functions)


def rustc_errors(path):
    """The errors of a program: function, line, column, code, message."""
    done = subprocess.run([*RUSTC, '--cap-lints', 'allow', '--crate-type', 'lib', '--emit', 'metadata', '--error-format=json',
                           '--out-dir', path.parent / 'out', path], text=True, capture_output=True)
    starts = [(i, m[1]) for i, line in enumerate(path.read_text().splitlines(), 1) if (m := re.match(r'pub fn (\w+)', line))]
    errors = []
    for line in done.stderr.splitlines():
        error = json.loads(line)
        spans = [s for s in error['spans'] if s['is_primary']]
        if error['level'] == 'error' and spans:
            message = error['message']
            code = (error['code'] or {}).get('code') or ('lifetime' if message.startswith(WITHOUT_CODE) else None)
            span = spans[0]
            while span['expansion']:  # In a macro: where it is used.
                span = span['expansion']['span']
            row, column = span['line_start'], span['column_start']
            errors.append(([f for i, f in starts if i <= row][-1], row, column, code, message))
    return errors


def lean_outcome(path, case):
    done = subprocess.run([LEAN / '.lake/build/bin/rustlight', path, case], text=True, capture_output=True)
    return done.stdout.strip().partition('\t')[2] or done.stderr[:200]


def judge(errors, lean):
    """What the two say: `same`, or what is wrong. A value is compared later."""
    if any(code not in CODES for _, _, _, code, _ in errors):
        return 'left out'
    refused = re.match(r'refused \((\w+)(?: in ([^)]*))?\): (?:(\w+): )?', lean)
    if not refused:
        return 'missed' if errors else 'value'
    if refused[1] != 'borrow':
        return f'refused by the stage {refused[1]}'
    if not errors:
        return 'false rejection'
    here = sorted((row, column, code) for f, row, column, code, _ in errors if f == refused[2])
    if not here:
        return 'other function'
    return 'same' if refused[3] in {c for r, k, c in here if (r, k) == here[0][:2]} else 'other code'


def main():
    numbers = [int(x) for x in sys.argv[1:] if x != '-v']
    count, seed = [*numbers, *(300, 1)[len(numbers):]][:2]
    rng = random.Random(seed)
    texts = [HEADER + Gen(rng, i).text() for i in range(count)]
    if len(numbers) > 2:
        return print(texts[numbers[2]])
    run(['lake', 'build', 'rustlight'], cwd=LEAN)
    tally, wrong = {}, []

    def one(i):
        path = directory / f'program_{i}.rs'
        path.write_text(texts[i])
        return rustc_errors(path), lean_outcome(path, f'case_{i}')

    with tempfile.TemporaryDirectory() as temporary, ThreadPoolExecutor(WORKERS) as pool:
        directory = pathlib.Path(temporary)
        (directory / 'out').mkdir()
        results = list(pool.map(one, range(count)))
        verdicts = [judge(*r) for r in results]
        good = [i for i, v in enumerate(verdicts) if v == 'value']
        calls = ''.join(f'println!("{i}\\t{{}}", outcome(case_{i}));\n' for i in good)
        functions = ''.join(texts[i][len(HEADER):] for i in good)
        values = dict(line.split('\t') for line in rust(
            directory, 'values', f'{HEADER}{functions}{SHOW}{OUTCOME}fn main() {{ hook();\n{calls}}}').splitlines())
    for i, ((errors, lean), verdict) in enumerate(zip(results, verdicts)):
        if verdict == 'value':
            verdict = 'accepted' if values[str(i)] == lean else 'other value'
        tally[verdict] = tally.get(verdict, 0) + 1
        if verdict not in ('same', 'accepted', 'left out') or verdict == 'left out' and '-v' in sys.argv:
            wrong.append(i)
            said = [f'{f}:{row}: {code} {message}' for f, row, _, code, message in sorted(errors, key=lambda e: e[1:3])[:3]]
            print(f'case_{i}: {verdict}\n    rustc: {said or values.get(str(i), "accepted")}\n    Lean:  {lean}')
    differences = sum(tally.get(v, 0) for v in tally if v not in ('same', 'accepted', 'left out'))
    print(f'{count} programs: {tally.pop("accepted", 0)} accepted with the same value, {tally.pop("same", 0)} rejected with the '
          f'same error, {tally.pop("left out", 0)} left out, {differences} differences', tally or '')
    return 1 if differences else 0


if __name__ == '__main__':
    sys.exit(main())
