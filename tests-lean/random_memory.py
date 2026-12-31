#!/usr/bin/env python3
"""Compare the memory model with Miri on random unsafe programs.

    python3 tests-lean/random_memory.py [PROGRAMS [SEED [NUMBER]]]

A program declares a few random types (structs, enums and unions with random `repr`s,
niches and cells), makes storage for them (variables, boxes, blocks of `alloc`, statics,
vectors, `Rc`, `RefCell`), and then reads, writes, copies, swaps, transmutes and compares
through pointers that are cast to other types and moved to other offsets, also in loops
and in functions with references as arguments. In between it uses the safe owners of the
same storage: guards, clones and `Weak`s, boxes made of raw pointers, halves of slices.
Pointers become numbers and pointers again, references come from the patterns of enums
whose variant then changes, and places are behind overloaded operators (`v[i]`, `v[a..b]`,
`(*m).f` of a `ManuallyDrop`, an `Rc` or a guard), which make a new reference to all that is
behind them each time. Owners are taken apart and made again for another type (`from_raw`,
`from_raw_parts`), values are seen as cells, values with a `Drop` come to their place as
bytes, and nothing is read and written through pointers to anywhere. Functions are called
through pointers that were cast to other argument types, and pointers to anything are kept as
function pointers. Enums have variants without values, there are references to strings and
constants, places at bare addresses (`&raw const (*p).f` with `p` null), and the `Drop` of a
part uses the whole value through another pointer. Pointers move in an `AtomicPtr`, slices
are taken apart (`split_first_mut`, `as_chunks_mut`), and vectors move their elements
(`drain`, `retain`, `split_off`). Closures capture some of the storages, by reference or with
`move`; other pointers to the same storages are used between their calls, and the closures are
boxed, given to functions, copied as bytes and called behind a `*mut ()`. Guards lead to parts of
a `RefCell`, arrays become arrays of references, references go through functions with `?`, and
parts of a variable or a box are written after they were moved out. Single bytes of pointers are
read as numbers, but only used where the address does not matter. Half of the programs have a
theme, one of these things that is used more often than the others.

The generator keeps the bytes and the borrows of every storage, so it knows what is
defined: about 60 % of the programs are, and the others have one operation that is not.
This only steers it; the expected outcome is the one of Miri. Lean has to give the same
number, or the same kind of undefined behaviour. The exit code is 1 if there is a
difference; where only the kind is another one, it is printed, but it is no difference.
It is also 1 if Miri could run none of the programs.

Three classes of differences are accepted, and counted by their names:

* `one source`: an access through a pointer that was a number comes from one of the exposed
  pointers in Lean, the same one for all bytes and all borrows. Miri decides that for each
  byte and each borrow, so it misses some undefined behaviour (its test
  `wildcard/undetected_ub.rs`). A difference is in this class if the generator, too, finds no
  single pointer that allows the access.
* `moved out`: the storage of a variable that was moved reads as uninitialised in Lean, while
  Miri keeps the bytes. Only a program that reads such a storage is in this class.
* `only number`: a reference in a `ManuallyDrop` that is only a number is no value in Lean.

With a NUMBER the text of this program is printed.

What Lean is known not to have is left out: see `limited`. So is what is in `OPEN`, which
Lean has wrong as yet, and functions of another calling convention, which Lean does not keep
in its types. The layouts of the types are asked from rustc; a type to which the newer rustc
of Miri gives another one is left out.
`MIRI_SYSROOT` is the sysroot of Miri if it is not at its usual place. A thousand
programs take one to two minutes.
"""
from __future__ import annotations

import collections
import os
import pathlib
import random
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

from check import LEAN, RUSTC
from memory import MIRI, WORKERS, undefined

BATCH = 16
MOST = 48  # the size of the largest type
# What Lean has wrong as yet is not generated; take a name out when it is right. The names in use are `zeroed boxes`
# (`Box::<T>::new_zeroed()` of a type with padding), `parts of moved storage` (a write to a field of a variable after a
# move out of it), `drained values` (a `Drain` that is dropped before it has given values that are not valid), `pointers
# to arrays` (`==` and `<` for `*const [T; N]`), `casts of functions` (`f as usize`, if `f` leads to no function), `counters
# of Rc` (the functions of an `Rc` beside a `&mut` to its value that was written), `given closures` (a closure that went
# through a generic function) and `bytes into moved variables` (`ptr::copy` to a variable after a move out of it).
OPEN = set()
HEADER = '''use std::alloc::{Layout, alloc, alloc_zeroed, dealloc, realloc};
use std::cell::{Cell, Ref, RefCell, RefMut, UnsafeCell};
use std::mem::{self, ManuallyDrop, MaybeUninit};
use std::ptr::{self, NonNull};
use std::rc::{Rc, Weak};
use std::sync::atomic::{AtomicPtr, Ordering};

fn m(h: u64, x: u64) -> u64 {
    h.wrapping_mul(31).wrapping_add(x)
}

fn id(x: usize) -> usize {
    x
}
'''


# Functions that get closures, and functions with `?`; a program has those that it uses.
HELPERS = {
    'call_once': 'fn call_once(f: impl FnOnce() -> u64) -> u64 { f() }',
    'call_twice': 'fn call_twice(mut f: impl FnMut() -> u64) -> u64 { let a: u64 = f(); m(a, f()) }',
    'call_shared': 'fn call_shared(f: &dyn Fn() -> u64) -> u64 { let a: u64 = f(); m(a, f()) }',
    'call_dyn': 'fn call_dyn(f: &mut dyn FnMut() -> u64) -> u64 { let a: u64 = f(); m(a, f()) }',
    'call_generic': 'fn call_generic<F: FnMut() -> u64>(f: &mut F) -> u64 { let a: u64 = f(); m(a, f()) }',
    'read_between': 'unsafe fn read_between(mut f: impl FnMut() -> u64, p: *const u8) -> u64 { let a: u64 = f(); let b: u64 = unsafe { *p } as u64; m(m(a, b), f()) }',
    'write_between': 'unsafe fn write_between(mut f: impl FnMut() -> u64, p: *mut u8) -> u64 { let a: u64 = f(); unsafe { *p = 1; } m(a, f()) }',
    'give': 'fn give<F>(f: F) -> F { f }',
    'boxed': "fn boxed<'a>(f: impl FnMut() -> u64 + 'a) -> Box<dyn FnMut() -> u64 + 'a> { Box::new(f) }",
    'runner': 'unsafe fn run<F: FnMut() -> u64>(p: *mut ()) -> u64 { unsafe { (*(p as *mut F))() } }\nfn runner<F: FnMut() -> u64>(_f: &F) -> unsafe fn(*mut ()) -> u64 { run::<F> }',
    'bytes_of': 'fn bytes_of<F>(f: &F) -> MaybeUninit<F> {\n    let mut u: MaybeUninit<F> = MaybeUninit::uninit();\n'
                '    unsafe { ptr::copy_nonoverlapping(f as *const F as *const u8, u.as_mut_ptr() as *mut u8, mem::size_of::<F>()); }\n    u\n}',
    'try_mut': "unsafe fn try_mut<'a, T>(p: *mut T) -> Option<&'a mut T> { let r: &mut T = unsafe { p.as_mut() }?; Some(r) }",
    'try_ref': "unsafe fn try_ref<'a, T>(p: *const T, n: u8) -> Result<&'a T, u8> { let r: &T = unsafe { p.as_ref() }.ok_or(n)?; if n > 9 { Err(n)?; } Ok(r) }",
    'try_read': 'unsafe fn try_read<T: Copy>(p: *const T, n: u32) -> Result<T, u32> { let c: char = char::from_u32(n).ok_or(n)?; if c == \'x\' { return Err(1); } Ok(unsafe { *p.as_ref().ok_or(2u32)? }) }',
    'try_both': "unsafe fn try_both<'a, A, B>(p: *mut A, q: *mut B) -> Option<(&'a mut A, &'a mut B)> { let a: &mut A = unsafe { p.as_mut() }?; Some((a, unsafe { q.as_mut() }?)) }",
}


# ---------------------------------------------------------------- types

class Type:
    """`parts`: for each its text after a place, its offset and its type; of an enum none. `variants`: for each
    its name, the types and the offsets of its fields, and the bytes that tell it."""
    def __init__(self, name, kind, size=0, align=1, parts=(), **more):
        self.name, self.kind, self.size, self.align, self.parts = name, kind, size, align, list(parts)
        self.to = self.decl = None
        self.variants, self.uses = [], []
        self.empty = False  # there are also variants that no value has
        self.packed = self.aligned = self.signed = self.mut = self.ref = self.nonnull = self.differs = False
        self.__dict__.update(more)

    def paths(self, depth=3):
        """All parts, also those in parts: text, offset, type, and whether it is in a packed struct."""
        if not depth:
            return []
        return [x for text, o, t in self.parts for x in
                [(text, o, t, self.packed)] + [(text + a, o + b, u, self.packed or c) for a, b, u, c in t.paths(depth - 1)]]

    def all(self):
        """The type and those in it, and those behind its pointers."""
        return [self] + [v for u in self.uses for v in u.all()]

    def fat(self):
        return self.kind == 'ptr' and self.to.kind == 'slice'

    def cells(self):
        """There is a cell in it, so it is not `Copy`."""
        return self.kind == 'cell' or self.kind != 'ptr' and any(u.cells() for u in self.uses)


INTS = {n: Type(n, 'int', s, s, signed=n[0] == 'i') for n, s in
        [('u8', 1), ('i8', 1), ('u16', 2), ('i16', 2), ('u32', 4), ('i32', 4), ('u64', 8), ('i64', 8), ('usize', 8),
         ('isize', 8), ('u128', 16), ('i128', 16)]}
BOOL, CHAR, UNIT = Type('bool', 'bool', 1, 1), Type('char', 'char', 4, 4), Type('()', 'unit')
U8 = INTS['u8']
NEVER = Type('Never', 'never', decl='#[derive(Clone, Copy)]\npub enum Never {}')


def array(t, n):
    return Type(f'[{t.name}; {n}]', 'array', t.size * n, t.align, [(f'[{i}]', i * t.size, t) for i in range(n)], to=t, uses=[t],
                aligned=t.aligned)


def slice_of(t, n):
    return Type(f'[{t.name}]', 'slice', t.size * n, t.align, [(f'[{i}]', i * t.size, t) for i in range(n)], to=t, uses=[t], count=n)


def uninit(t, name='MaybeUninit', kind='uninit'):
    """Also a `ManuallyDrop` (`manual`) and a `Cell` or `UnsafeCell` (`cell`): a type with the layout of `t`."""
    return Type(f'{name}<{t.name}>', kind, t.size, t.align, to=t, uses=[t], aligned=t.aligned)


def pointer(t, mut=False, ref=False):
    size = 16 if t.kind == 'slice' else 8
    name = f"&'static {t.name}" if ref else f'*{"mut" if mut else "const"} {t.name}'
    return Type(name, 'ptr', size, 8, to=t, mut=mut, ref=ref, uses=[t])


def nonnull(t):
    return Type(f'NonNull<{t.name}>', 'ptr', 8, 8, to=t, mut=True, nonnull=True, uses=[t])


def compose(t, values):
    """An expression for a value from those of its parts."""
    inside = ', '.join(v for _, v in values)
    if t.kind in ('tuple', 'array'):
        return f'[{inside}]' if t.kind == 'array' else f'({inside}{"," * (len(values) == 1)})'
    if values[0][0][1].isdigit():
        return f'{t.name}({inside})'
    return f'{t.name} {{ {", ".join(f"{text[1:]}: {v}" for text, v in values)} }}'


EMPTY = [UNIT, UNIT, array(UNIT, 3), array(U8, 0), array(INTS['u16'], 0), array(INTS['u64'], 0)]


class Types:
    """The random types of a run, with the layouts that rustc gives them."""
    def __init__(self, rng, count):
        self.rng, self.known, self.named = rng, {}, []
        for i in range(count):
            self.named.append(self.declare(i))
        self.shared = [self.with_cell() for _ in range(6 + count // 8)]
        self.nested = [self.used_niche(rng.randrange(1, 4)) for _ in range(6 + count // 8)]
        self.ask()
        self.shared = [t for t in self.shared if t.size <= MOST and self.same(t)]
        self.nested = [t for t in self.nested if t.size <= MOST and self.same(t)]
        self.named = [t for t in self.named if t.size <= MOST and self.same(t)]

    def prim(self):
        return self.rng.choice([*INTS.values(), U8, INTS['u16'], INTS['u32'], INTS['i32'], BOOL, BOOL, CHAR, CHAR])

    def plain(self, t):
        """Without pointers."""
        return t.kind != 'ptr' and all(map(self.plain, t.uses))

    def same(self, t):
        """The rustc of Miri is newer; it gives the type the same layout."""
        return not t.differs and all(map(self.same, t.uses))

    def field(self, depth=2, small=False):
        rng, r = self.rng, self.rng.random()
        if not depth or r < 0.55:
            return self.prim()
        if r < 0.68 and self.named:
            return rng.choice(self.named[-12:])
        if r < 0.78:
            return self.keep(array(self.field(depth - 1, True), rng.choice([0, 1, 2, 2, 3, 3, 4, 5])))
        if r < 0.83:
            return self.tuple([self.field(depth - 1, True) for _ in range(rng.randrange(1, 4))])
        if r < 0.88:
            used = self.option(rng.choice([self.keep(pointer(self.prim(), ref=True)), self.keep(nonnull(self.prim()))]))
            niche = [BOOL, CHAR, self.option(BOOL), self.option(CHAR), used, self.option(used), self.tuple([used, self.prim()])] + [
                t for t in self.named[-12:] if t.kind == 'enum'] * 3
            return self.option(rng.choice(niche) if rng.random() < 0.6 else self.field(depth - 1, True))
        if r < 0.895:
            return UNIT
        if r < 0.91:
            return self.keep(uninit(self.field(depth - 1, True)))
        if r < 0.92:
            return self.keep(uninit(self.field(depth - 1, True), 'ManuallyDrop', 'manual'))
        if rng.random() < 0.3:
            to = self.prim()
            used = self.option(self.keep(pointer(to, ref=True)) if rng.random() < 0.5 else self.keep(nonnull(to)))
            r = rng.random()
            return used if r < 0.4 else self.option(used) if r < 0.6 else self.tuple([used, self.prim()]) if r < 0.8 else self.keep(array(used, 2))
        to = rng.choice([t for t in self.named[-12:] if self.plain(t)] or [self.prim()]) if rng.random() < 0.3 else self.prim()
        if rng.random() < 0.15:
            t = self.keep(nonnull(to))
            return self.option(t) if rng.random() < 0.5 else t
        if rng.random() < 0.15:
            to = slice_of(to, 0)
        r = rng.random()
        if r < 0.25:
            return self.option(self.keep(pointer(to, ref=True)))
        return self.keep(pointer(to, r < 0.5, r > 0.8))

    def used_niche(self, depth):
        """An `Option` of a type that has no value to spare, and types with such a type in it"""
        rng = self.rng
        to = self.prim()
        t = self.option(self.keep(pointer(to, ref=True)) if rng.random() < 0.5 else self.keep(nonnull(to)))
        for _ in range(depth):
            r = rng.random()
            t = self.option(t) if r < 0.45 else self.tuple(rng.sample([t, self.prim()], 2)) if r < 0.65 else \
                self.tuple([t, self.prim(), rng.choice([BOOL, CHAR])]) if r < 0.85 else self.keep(array(t, 1))
        return t

    def with_cell(self):
        """A type for shared references through which some bytes may be written."""
        rng = self.rng
        cell = lambda: self.keep(uninit(self.prim(), rng.choice(['Cell', 'Cell', 'UnsafeCell']), 'cell'))
        r = rng.random()
        if r < 0.2:
            ts = [self.keep(uninit(cell(), 'ManuallyDrop', 'manual')), self.prim()]
            name = f'V{len(self.known)}'
            t = Type(name, 'union', parts=[(f'.{chr(97 + k)}', 0, u) for k, u in enumerate(ts)], uses=ts)
            t.decl = f'{rng.choice(["", "#[repr(C)] "])}pub union {name} {{ a: {ts[0].name}, b: {ts[1].name} }}'
            return self.keep(t)
        if r < 0.4:
            return cell()
        if r < 0.7:
            return self.tuple(rng.sample([cell(), self.prim(), rng.choice([cell(), self.prim()])], 3)[:rng.randrange(2, 4)])
        return self.keep(array(cell(), rng.randrange(1, 4))) if r < 0.85 else self.option(cell())

    def keep(self, t):
        return self.known.setdefault(t.name, t)

    def tuple(self, ts):
        name = '(' + ', '.join(t.name for t in ts) + ',' * (len(ts) == 1) + ')'
        return self.keep(Type(name, 'tuple', parts=[(f'.{i}', None, t) for i, t in enumerate(ts)], uses=ts,
                              aligned=any(t.aligned for t in ts)))

    def option(self, t):
        return self.keep(Type(f'Option<{t.name}>', 'enum', variants=[['None', [], [], {}], ['Some', [t], [], {}]], uses=[t],
                              aligned=t.aligned))

    def declare(self, i):
        rng, r = self.rng, self.rng.random()
        if r < 0.55:
            repr_ = rng.choice([None] * 5 + ['C'] * 5 + ['packed', 'packed', 'packed(2)', 'C, packed', 'align(8)', 'align(16)',
                                                         'C, align(4)', 'transparent'])
            ts = [self.field() for _ in range(1 if repr_ == 'transparent' else rng.randrange(1, 5))]
            if repr_ and 'packed' in repr_ and any(t.aligned for t in ts):
                repr_ = 'C'
            named = rng.random() < 0.7
            names = [chr(97 + k) if named else str(k) for k in range(len(ts))]
            body = f' {{ {", ".join(f"{n}: {t.name}" for n, t in zip(names, ts))} }}' if named else f'({", ".join(t.name for t in ts)});'
            t = Type(f'S{i}', 'struct', parts=[('.' + n, None, t) for n, t in zip(names, ts)], uses=ts)
            t.decl, t.packed = f'struct S{i}{body}', bool(repr_) and 'packed' in repr_
        elif r < 0.82:
            fieldless = rng.random() < 0.3
            repr_ = rng.choice([None] * 6 + ['u8', 'u8', 'C', 'i16', 'u32', 'u8' if fieldless else 'C, u8'])
            number = rng.choice([-1, 0, 1, 5]) if repr_ and repr_ != 'C' and rng.random() < 0.5 and 'u' not in repr_ else 0
            variants = []
            for k in range(rng.randrange(1 if repr_ is None else 2, 5)):
                ts = [] if fieldless or rng.random() < 0.25 else [self.field(1) for _ in range(rng.randrange(1, 3))]
                variants.append([chr(65 + k), ts, [], {}])
            if repr_ == 'C, u8' and not any(v[1] for v in variants):
                repr_ = 'u8'
            t = Type(f'E{i}', 'enum', variants=variants, uses=[u for v in variants for u in v[1]])
            told = [n + (f'({", ".join(u.name for u in ts)})' if ts else '') + (f' = {number}' if number and k == 0 else '')
                    for k, (n, ts, _, _) in enumerate(variants)]
            if not number and rng.random() < 0.2:
                t.empty = True
                for n in 'XY'[:rng.choice([1, 1, 2])]:
                    ts = [NEVER] + [self.field(1) for _ in range(rng.choice([0, 0, 1]))]
                    t.uses += ts
                    told.insert(rng.randrange(len(told) + 1), f'{n}({", ".join(u.name for u in rng.sample(ts, len(ts)))})')
            t.decl = f'enum E{i} {{ {", ".join(told)} }}'
        else:
            repr_ = rng.choice([None, 'C', 'C', 'C'])
            ts = [self.field() for _ in range(rng.randrange(2, 4))]
            t = Type(f'U{i}', 'union', parts=[(f'.{chr(97 + k)}', 0, u) for k, u in enumerate(ts)], uses=ts)
            t.decl = f'union U{i} {{ {", ".join(f"{chr(97 + k)}: {u.name}" for k, u in enumerate(ts))} }}'
        t.aligned = bool(repr_) and 'align' in repr_ or any(u.aligned for u in t.uses if u.kind != 'ptr')
        t.decl = '#[derive(Clone, Copy)]\n' + (f'#[repr({repr_})]\n' if repr_ else '') + 'pub ' + t.decl
        return self.keep(t)

    def example(self, t):
        """A value to look at the layout of an enum."""
        if t.kind == 'enum':
            n, ts, _, _ = t.variants[0]
            return self.variant(t, n, [self.example(u) for u in ts])
        if t.kind in ('struct', 'union', 'tuple', 'array'):
            return compose(t, [(text, self.example(u)) for text, _, u in t.parts][:1 if t.kind == 'union' else None])
        if t.kind in ('uninit', 'manual', 'cell'):
            return f'{t.name.split("<")[0]}::new({self.example(t.to)})'
        if t.nonnull:
            return 'NonNull::dangling()'
        if t.ref:
            return f'unsafe {{ std::mem::transmute::<{"(usize, usize)" if t.fat() else "usize"}, {t.name}>({"(64, 0)" if t.fat() else "64"}) }}'
        return f'unsafe {{ std::mem::zeroed::<{t.name}>() }}'

    @staticmethod
    def variant(t, n, values):
        return (n if t.name[0] == 'O' else f'{t.name}::{n}') + (f'({", ".join(values)})' if values else '')

    def ask(self):
        """Fill in the sizes and the offsets, and the bytes that tell a variant: those that a value always has, and with
        another one of which the discriminant is another."""
        types = [t for t in self.known.values() if t.kind in ('tuple', 'struct', 'union', 'enum')]
        lines = []
        for i, t in enumerate(types):
            offsets = ', '.join(f'std::mem::offset_of!({t.name}, {text[1:]})' for text, _, _ in t.parts if t.kind != 'union')
            lines.append(f'println!("{i} {{}} {{}} {{:?}}", size_of::<{t.name}>(), align_of::<{t.name}>(), [{offsets}] as [usize; _]);')
            for n, ts, _, _ in t.variants:
                xs = [f'x{k}' for k in range(len(ts))]
                pattern = self.variant(t, n, xs)
                value = self.variant(t, n, [self.example(u) for u in ts])
                lines.append(f'''{{
        let mut b: [MaybeUninit<{t.name}>; 2] = [const {{ MaybeUninit::uninit() }}; 2];
        let mut o: Vec<usize> = vec![];
        for (b, k) in b.iter_mut().zip([0x5au8, 0xa5]) {{
            unsafe {{ b.as_mut_ptr().write_bytes(k, 1); }}
            scrub(k);
            #[inline(never)] fn put(p: *mut {t.name}) {{ unsafe {{ p.write({value}); }} }}
            put(b.as_mut_ptr());
            let p = b.as_ptr();
            o = match unsafe {{ &*p }} {{ {pattern} => vec![{", ".join(f"{x} as *const _ as *const u8 as usize - p as usize" for x in xs)}], _ => panic!() }};
        }}
        show(&o, &b);
    }}''')
        text = 'use std::cell::{Cell, UnsafeCell};\nuse std::mem::{ManuallyDrop, MaybeUninit};\nuse std::ptr::NonNull;\n' + NEVER.decl + '\n' + '\n'.join(t.decl for t in types if t.decl) + f'''
#[inline(never)] fn scrub(k: u8) {{ let a = [k; 4096]; std::hint::black_box(&a); }}
fn show<T>(o: &[usize], values: &[MaybeUninit<T>; 2]) {{
    let n = size_of::<T>();
    let b: &[u8] = unsafe {{ std::slice::from_raw_parts(values as *const _ as *const u8, 2 * n) }};
    println!("{{:?}} {{:?}}", o, (0..n).filter(|&i| b[i] == b[n + i] && tells(&values[0], i)).map(|i| (i, b[i])).collect::<Vec<_>>());
}}
fn tells<T>(value: &MaybeUninit<T>, i: usize) -> bool {{
    [1u8, 2, 0x80, 0xff].iter().any(|x| unsafe {{
        let mut other: MaybeUninit<T> = std::ptr::read(value);
        *(other.as_mut_ptr() as *mut u8).add(i) ^= x;
        std::mem::discriminant(&*other.as_ptr()) != std::mem::discriminant(&*value.as_ptr())
    }})
}}
''' + '\n'.join(f'fn show_{i}() {{\n    {line}\n}}' for i, line in enumerate(lines)) + \
            '\nfn main() {\n' + '\n'.join(f'    show_{i}();' for i in range(len(lines))) + '\n}\n'
        with tempfile.TemporaryDirectory() as directory:
            source, program = pathlib.Path(directory) / 'layouts.rs', pathlib.Path(directory) / 'layouts'
            source.write_text(text)
            answers = []
            for rustc in (RUSTC, [MIRI[0].with_name('rustc'), *RUSTC[2:]]):
                subprocess.run([*rustc, '-A', 'warnings', '-o', program, source], check=True)
                answers.append(subprocess.run([program], text=True, capture_output=True, check=True).stdout.splitlines())
            said = zip(*answers)
        def answer(t):
            stable, nightly = next(said)
            t.differs = t.differs or stable != nightly
            return stable
        for t in types:
            _, size, align, offsets = answer(t).split(' ', 3)
            t.size, t.align = int(size), int(align)
            if t.kind != 'union':
                t.parts = [(text, o, u) for (text, _, u), o in zip(t.parts, eval(offsets))]
            for v in t.variants:
                offsets, bytes_ = re.fullmatch(r'(\[.*?\]) (\[.*\])', answer(t)).groups()
                v[2], v[3] = eval(offsets), dict(eval(bytes_))
        # Arrays and the like may be of types that were not known.
        def fill(t):
            for u in t.uses:
                fill(u)
            if t.kind == 'array':
                t.__dict__.update(array(t.to, len(t.parts)).__dict__)
            elif t.kind in ('uninit', 'manual', 'cell', 'slice'):
                t.size, t.align = t.to.size * getattr(t, 'count', 1), t.to.align
        for t in self.known.values():
            fill(t)
        for t in types:
            covered = [{i for o, u in zip(v[2], v[1]) for i in range(o, o + u.size)} for v in t.variants]
            # Padding may have been written together with the tag, but not in every variant. A tag of its own is
            # beside the fields of all variants; else it is in a field that only one of them has.
            told = [set(v[3]) - c for v, c in zip(t.variants, covered)]
            tag = set.intersection(*told) if told else set()
            tag = tag or {i for i in range(t.size) if sum(i in a for a in told) == len(told) - 1 == sum(i not in c for c in covered)}
            for v, a in zip(t.variants, told):
                v[3] = {i: b for i, b in v[3].items() if i in a & tag}


# ---------------------------------------------------------------- bytes

# A byte is `None` if it is not initialised, a number, or `(pointer, i)`: the byte `i` of a pointer.

def number(bs):
    return int.from_bytes(bytes(bs), 'little') if all(isinstance(b, int) for b in bs) else None


def whole(bs):
    """The pointer that the first eight bytes are."""
    b = bs[0]
    return b[0] if isinstance(b, tuple) and all(isinstance(c, tuple) and c == (b[0], i) for i, c in enumerate(bs[:8])) else None


def variant_of(t, bs):
    told = [v for v in t.variants if v[3] and all(bs[i] == b for i, b in v[3].items())]
    return (told or [v for v in t.variants if not v[3]] or [None])[0]


def valid(t, bs):
    """The bytes are a value of the type."""
    if t.kind == 'int':
        return number(bs) is not None
    if t.kind == 'bool':
        return number(bs) in (0, 1)
    if t.kind == 'char':
        n = number(bs)
        return n is not None and (n < 0xd800 or 0xdfff < n <= 0x10ffff)
    if t.kind == 'ptr':
        p = whole(bs)
        if t.fat():
            n = number(bs[8:])
            if n is None or n > 1000 or p is None:
                return False
        if not t.ref:
            return p is not None or (number(bs) or not t.nonnull and number(bs) == 0) not in (None, False)
        size = t.to.to.size * n if t.fat() else t.to.size
        return p is not None and p.fits(p.offset, size, t.to.align) and p.store.access(p.tag, p.offset, size, False, True)
    if t.kind == 'enum':
        v = variant_of(t, bs)
        return v is not None and all(valid(u, bs[o:o + u.size]) for u, o in zip(v[1], v[2]))
    if t.kind in ('union', 'uninit'):
        return True
    if t.kind in ('manual', 'cell'):
        return valid(t.to, bs)
    return all(valid(u, bs[o:o + u.size]) for _, o, u in t.parts)


def data(t):
    """The offsets of the bytes that some value has."""
    if t.kind == 'enum':
        return {i for v in t.variants for i in v[3]} | {o + i for v in t.variants for u, o in zip(v[1], v[2]) for i in data(u)}
    if t.kind in ('uninit', 'manual', 'cell'):
        return data(t.to)
    if t.kind in ('tuple', 'struct', 'array', 'union'):
        return {o + i for _, o, u in t.parts for i in data(u)}
    return set(range(t.size))


def copied(t, bs):
    """The bytes after a copy as a value of the type: those between the parts are lost."""
    if t.kind == 'enum':
        v = variant_of(t, bs)
        new = [None] * t.size
        for i, b in v[3].items():
            new[i] = b
        for u, o in zip(v[1], v[2]):
            new[o:o + u.size] = copied(u, bs[o:o + u.size])
        return new
    if t.kind in ('manual', 'cell'):
        return copied(t.to, bs)
    if t.kind in ('union', 'uninit'):
        some = data(t)
        return [b if i in some else None for i, b in enumerate(bs)]
    if t.kind in ('tuple', 'struct', 'array', 'slice'):
        new = [None] * t.size
        for _, o, u in t.parts:
            new[o:o + u.size] = copied(u, bs[o:o + u.size])
        return new
    return list(bs)


def shared(t):
    """The offsets of the bytes that may be written behind a shared reference; for an enum or a union all."""
    if t.kind == 'cell' or t.kind in ('enum', 'union') and t.cells():
        return set(range(t.size))
    return {o + i for _, o, u in t.parts for i in shared(u)} if t.cells() else set()


def only_number(t, bs, inside=False):
    """A reference or a box in a `ManuallyDrop` that is only a number."""
    if t.kind == 'ptr':
        return inside and t.ref and bool(number(bs[:8]))
    if t.kind == 'enum':
        v = variant_of(t, bs)
        return v is not None and any(only_number(u, bs[o:o + u.size], inside) for u, o in zip(v[1], v[2]))
    if t.kind in ('manual', 'cell'):
        return only_number(t.to, bs, inside or t.kind == 'manual')
    return t.kind not in ('union', 'uninit') and any(only_number(u, bs[o:o + u.size], inside) for _, o, u in t.parts)


def limited(t, bs):
    """Lean does not have such a value: a `MaybeUninit` of an enum with bytes that its variant does not have, a
    pointer to a slice that is only a number, or a reference to a type without bytes that is only a number."""
    if t.kind == 'uninit' and valid(t.to, bs) and any(u.kind == 'enum' for u in t.to.all()) and copied(t.to, bs) != copied(t, bs):
        return True
    if t.kind == 'enum':
        v = variant_of(t, bs)
        return v is not None and any(limited(u, bs[o:o + u.size]) for u, o in zip(v[1], v[2]))
    if t.kind in ('uninit', 'manual', 'cell'):
        return valid(t.to, bs) and limited(t.to, bs)
    if t.fat():
        return number(bs[:8]) is not None
    if t.kind == 'ptr' and t.ref and not t.to.size:
        return bool(number(bs))
    return t.kind != 'union' and any(limited(u, bs[o:o + u.size]) for _, o, u in t.parts)


# ---------------------------------------------------------------- storage and pointers

class Borrow:
    """A reference to a storage: for each byte its state (`Reserved`, `C` if it was read by others meanwhile, `Active`,
    `Frozen`, `Disabled`; `X` in a cell, `I` for a `&mut` to a cell), and whether it was used."""
    def __init__(self, parent, size, state):
        self.parent, self.states, self.used, self.protected = parent, [state] * size, [False] * size, False


# The tag of a pointer that was a number: it may be any of the pointers that became numbers.
ANY = Borrow(None, 0, '')


class Storage:
    journal = None  # a list of all accesses, while the body of a closure is made

    def __init__(self, name, kind, size, align, bs):
        self.name, self.kind, self.size, self.align, self.bytes = name, kind, size, align, bs
        self.live, self.readonly, self.layout = True, False, None
        self.strong, self.weak, self.guard, self.mapped = [], [], None, []  # the variables that own the block of an `Rc`; the guards of a `RefCell`
        self.root = Borrow(None, size, 'A')
        self.borrows, self.exposed = [self.root], []
        # What only follows if an access through a number comes from one pointer for all bytes and borrows: the bytes of
        # borrows that were disabled by that, and whether an access failed because of it.
        self.concluded, self.one_source = set(), False

    def expose(self, tag):
        b = tag or self.root
        if b is not ANY and b not in self.exposed:
            self.exposed.append(b)

    def ways(self, tag):
        """The borrows that an access may go through, one list for each pointer that it may come from. A reference made
        from a number comes from an older one."""
        above, b = [], tag or self.root
        while b and b is not ANY:
            above.append(b)
            b = b.parent
        if not b:
            return [above]
        age = self.borrows.index(above[-1]) if above else len(self.borrows)
        return [above + w for t in self.exposed if self.borrows.index(t) < age for w in self.ways(t)][:12]

    def access(self, tag, o, n, write, only_ask=False, without=()):
        """Whether the access is allowed; the states change unless `only_ask`. Without a tag it is the root. The bytes
        `without` do not take part."""
        if n <= 0:
            return True
        if Storage.journal is not None and not only_ask:
            Storage.journal.append((self, tag, o, n, write))
        ways = [{id(b) for b in w} for w in self.ways(tag)]
        tried = [self.through(w, o, n, write, without) for w in ways]
        fine = [new for ok, new in tried if ok]
        if not only_ask and tried:
            if not fine:
                there = [i for i in range(max(o, 0), min(o + n, self.size)) if i not in without]
                self.one_source |= any((b, i) in self.concluded for w in ways for b in w for i in there) or len(ways) > 1 and all(
                    len({id(b) in w for w in ways}) == 2 or any(self.through(w, i, 1, write, only=b)[0] for w in ways)
                    for i in there for b in self.borrows)
            elif len(fine) < len(tried):
                perhaps = {id(b) for e in self.exposed for w in self.ways(e) for b in w}
                self.concluded |= {(id(b), i) for new in fine for b, i, to, _ in new if to != b.states[i] and id(b) in perhaps}
            # What is different for the pointers that are possible stays as it is.
            for same in zip(*(fine or [tried[0][1]])):
                if all(x == same[0] for x in same):
                    b, i, to, used = same[0]
                    b.states[i], b.used[i] = to, used
        return bool(fine)

    def through(self, above, o, n, write, without=(), only=None):
        fine, new = True, []
        for b in [only] if only else self.borrows:
            for i in range(max(o, 0), min(o + n, self.size)):
                if i in without:
                    continue
                s = b.states[i]
                if id(b) in above:
                    fine = fine and s != 'D' and not (write and s == 'F') and not (write and b.protected and s == 'C')
                    to = 'A' if write and s != 'X' else s
                elif s == 'X' or s == 'I' and not b.protected:
                    to = s
                else:
                    to = 'D' if write else {'A': 'F', 'R': 'C' if b.protected else 'R'}.get(s, s)
                    fine = fine and not (b.protected and b.used[i] and (write and s != 'D' or s == 'A'))
                new.append((b, i, to, b.used[i] or id(b) in above))
        return fine, new

    def borrow(self, tag, o, n, mut, cells=()):
        self.access(tag, o, n, False, without=() if mut else {o + i for i in cells})
        b = Borrow(tag or self.root, self.size, 'R' if mut else 'F')
        for i in range(max(o, 0), min(o + n, self.size)):
            b.used[i] = True
            if i - o in cells:
                b.states[i] = 'I' if mut else 'X'
        self.borrows.append(b)
        return b

    def release(self, b):
        """The function that has the reference as argument returns."""
        b.protected = False
        for i in range(self.size):
            if b.used[i] and b.states[i] in 'AF':
                below = [c.states[i] for c in self.borrows]
                self.access(b, i, 1, b.states[i] == 'A')
                for c, s in zip(self.borrows, below):
                    a = c.parent
                    while a and a is not b:
                        a = a.parent
                    if a:
                        c.states[i] = s


class Pointer:
    """An expression for a pointer. `kind`: `raw`, `ref`, or `place` for a variable itself; `type` is what it
    points to."""
    def __init__(self, text, kind, mut, type_, store, offset, tag=None, place=None):
        self.text, self.kind, self.mut, self.type, self.store, self.offset, self.tag = text, kind, mut, type_, store, offset, tag
        self.given_place, self.packed = place, False
        self.borrowed = False  # a closure has captured the pointer by a reference
        # A place behind an overloaded operator: the variable that owns it, a shorter text for the fields, and what the
        # operators make references to, each time that the place is used.
        self.owner, self.short, self.targets = None, None, []

    def place(self):
        return self.given_place or (self.text if self.kind == 'place' else f'(*{self.text})')

    def raw(self):
        return self.text if self.kind == 'raw' else f'(&raw {self.word()} {self.place().strip("()") if self.kind == "ref" else self.place()})'

    def word(self):
        return 'mut' if self.mut else 'const'

    def rust_type(self):
        return f'*{self.word()} {self.type.name}' if self.kind == 'raw' else f'&{"mut " * self.mut}{self.type.name}'

    def fits(self, o, n, align):
        s = self.store
        return s is not None and s.live and 0 <= o and o + n <= s.size and o % align == 0 and s.align % align == 0


# ---------------------------------------------------------------- programs

class Program:
    def __init__(self, rng, number_, types):
        self.rng, self.number, self.count = rng, number_, 0
        self.named = rng.sample(types.named, min(len(types.named), rng.randrange(1, 5)))
        self.types = [*INTS.values(), BOOL, CHAR, U8, INTS['u16'], INTS['u32']]
        for t in self.named:
            self.types += [t, t, t] + [u for _, _, u, _ in t.paths()]
        for _ in range(4):
            t = rng.choice(self.types)
            n = rng.randrange(1, 5)
            if t.size * n <= MOST:
                self.types.append(array(t, n))
        if types.nested and rng.random() < 0.25:
            t = rng.choice(types.nested)
            self.named.append(t)
            self.types += [t, t] + [u for _, _, u, _ in t.paths()]
        self.types.append(uninit(rng.choice(self.types)))
        self.types.append(uninit(rng.choice(self.types), 'ManuallyDrop', 'manual'))
        self.cells = rng.sample(types.shared, min(len(types.shared), 4))
        self.used, self.functions, self.statics = set(), [], []
        self.lines, self.pool, self.stores, self.depth = [], [], [], 0
        self.fault = rng.random() < 0.3
        # Half of the programs are mostly about one thing, so that it happens more than once.
        self.theme = rng.choice(['numbers', 'numbers', 'match', 'owners', 'empty', 'behind', 'behind', 'retyped', 'retyped', 'drops', 'nothing', 'constants',
                                 'slices', 'slices', 'methods', 'methods', 'closures', 'closures', 'closures', 'closures', 'parts', 'parts', 'parts'] + [''] * 8)
        self.moved_out = False  # storage is read that a variable or a box was moved out of
        self.only_number = False  # a reference or a box in a `ManuallyDrop` may be only a number
        self.numbers = self.theme == 'numbers' or rng.random() < 0.15  # many pointers are made from numbers
        self.armed = self.done = False

    # Text

    def fresh(self, prefix):
        self.count += 1
        return f'{prefix}{self.count}'

    def put(self, line):
        self.lines.append(line)

    def name(self, t):
        """The name of a type, which the program then has to declare."""
        def use(t):
            if t.name not in self.used:
                self.used.add(t.name)
                for u in t.uses:
                    use(u)
                if t.decl:
                    self.declared.append(t.decl)
        use(t)
        return t.name

    declared: list

    # Values

    def value(self, t, depth=2):
        """An expression for a value of the type, and its bytes."""
        rng = self.rng
        self.name(t)
        if t.kind == 'int':
            low, high = (-(1 << 8 * t.size - 1), (1 << 8 * t.size - 1) - 1) if t.signed else (0, (1 << 8 * t.size) - 1)
            n = rng.choice([0, 1, 1, 2, 3, 65, 200, rng.randrange(low, high + 1), rng.randrange(low, high + 1), -1, low, high])
            n = n if low <= n <= high else rng.randrange(low, high + 1)
            return f'{n}{t.name}', list((n % (1 << 8 * t.size)).to_bytes(t.size, 'little'))
        if t.kind == 'bool':
            b = rng.randrange(2)
            return ['false', 'true'][b], [b]
        if t.kind == 'char':
            c = rng.choice(['a', 'Z', '0', '\\u{1}', '\\u{e9}', '\\u{10ffff}'])
            return f"'{c}'", list((int(c[3:-1], 16) if len(c) > 1 else ord(c)).to_bytes(4, 'little'))
        if t.kind == 'unit':
            return '()', []
        if t.kind == 'ptr':
            return self.pointer_value(t)
        if t.kind == 'uninit':
            if rng.random() < 0.2:
                return f'MaybeUninit::<{t.to.name}>::uninit()', [None] * t.size
            text, bs = self.value(t.to, depth)
            return f'MaybeUninit::new({text})', bs
        if t.kind in ('manual', 'cell'):
            text, bs = self.value(t.to, depth)
            return f'{t.name.split("<")[0]}::new({text})', bs
        if t.kind == 'array' and t.parts and rng.random() < 0.3:
            text, bs = self.value(t.to, depth)
            return f'[{text}; {len(t.parts)}]', bs * len(t.parts)
        if t.kind == 'enum':
            n, ts, os_, told = rng.choice(t.variants)
            vs = [self.value(u, depth) for u in ts]
            bs = [told.get(i) for i in range(t.size)]
            for u, o, (_, b) in zip(ts, os_, vs):
                bs[o:o + u.size] = b
            return Types.variant(t, n, [v for v, _ in vs]), bs
        parts = [rng.choice(t.parts)] if t.kind == 'union' else t.parts
        vs, bs = [], [None] * t.size
        for text, o, u in parts:
            v, b = self.value(u, depth)
            vs.append((text, v))
            bs[o:o + u.size] = b
        return compose(t, vs), bs

    def pointer_value(self, t):
        rng, to = self.rng, t.to
        unit = to.to if t.fat() else to
        counts = [rng.randrange(0, 4)] if t.fat() else [1]
        for _ in range(30):
            q = self.find('ref', [unit], count=counts[0], quiet=True)
            if q:
                break
        else:
            q = None
        if q is None:
            if t.nonnull:
                return 'NonNull::dangling()', list(to.align.to_bytes(8, 'little'))
            if not t.ref and not t.fat():
                return f'ptr::null{"_mut" * t.mut}()', [0] * 8
            # A new static that the pointer may lead to.
            if to.kind == 'slice':
                value, bs, n = '[]', [], 0
                type_ = f'[{unit.name}; 0]'
            else:
                pool, self.pool = self.pool, []
                (value, bs), n = self.value(to), 1
                self.pool = pool
                type_ = to.name
            g = self.fresh('G')
            self.statics.append(f'static {g}: {type_} = {value};')
            s = Storage(g, 'static', len(bs), unit.align, bs)
            s.readonly = True
            q = Pointer(f'(&raw const {g})' if to.kind != 'slice' else f'(&raw const {g} as *const {unit.name})', 'raw', False, unit, s, 0)
            counts = [n]
        text, tag = q.text, q.tag
        if t.fat():
            text = f'ptr::slice_from_raw_parts({text} as *const {unit.name}, {counts[0]})' + ' as *mut _' * t.mut
        if t.ref:
            q.store.access(q.tag, q.offset, unit.size * counts[0], False)
            tag = q.store.borrow(q.tag, q.offset, unit.size * counts[0], False)
            text = f'&*{text}'
        elif not t.fat():
            text = self.as_type(text, q.type, q.mut, to, t.mut)
            if t.nonnull:
                text = rng.choice([f'NonNull::new_unchecked({text})', f'NonNull::new({text}).unwrap()'])
        target = Pointer('', 'ref' if t.ref else 'raw', t.mut, to, q.store, q.offset, tag)
        return text, [(target, i) for i in range(8)] + (list(counts[0].to_bytes(8, 'little')) if t.fat() else [])

    @staticmethod
    def as_type(text, t, mut, u, want):
        return text if t.name == u.name and mut == want else f'{text} as *{"mut" if want else "const"} {u.name}'

    def fold(self, t, text, bs, depth=0):
        """A `u64` made from all of the value with these bytes in the place `text`."""
        rng = self.rng
        if t.kind == 'int':
            return f'({text} as u64) ^ (({text} >> 64) as u64)' if t.size == 16 else f'{text} as u64'
        if t.kind in ('bool', 'char'):
            return f'{text} as u64'
        if t.kind == 'ptr':
            p = whole(bs)
            if t.nonnull:
                text += '.as_ptr()'
            if p is None:
                return '5' if t.ref else f'{text}.is_null() as u64'
            unit, n = (t.to.to, number(bs[8:]) or 0) if t.fat() else (t.to, 1)
            size = unit.size * n
            if depth < 2 and n and p.fits(p.offset, size, unit.align) and p.store.access(p.tag, p.offset, size, False, True):
                inner = p.store.bytes[p.offset:p.offset + unit.size]
                if valid(unit, inner):
                    p.store.access(p.tag, p.offset, unit.size, False)
                    return self.fold(unit, f'(*{text})' + '[0]' * t.fat(), inner, depth + 1)
            if t.fat():
                return f'{text}.len() as u64'
            return '5' if t.ref else f'{text}.is_null() as u64'
        if t.kind == 'enum':
            v = variant_of(t, bs)
            if v is None:
                return '0'
            if not any(u for w in t.variants for u in w[1]) and t.decl and not t.empty and rng.random() < 0.5:
                return f'{text} as u64'
            names = [self.fresh('x') for _ in v[1]]
            inner = '7'
            for u, o, x in zip(v[1], v[2], names):
                inner = f'm({inner}, {self.fold(u, x, bs[o:o + u.size], depth)})'
            other = ', _ => 99' if len(t.variants) > 1 or t.empty else ''
            return f'match {text} {{ {Types.variant(t, v[0], names)} => {inner}{other} }}'
        if t.kind == 'manual':
            return self.fold(t.to, f'ManuallyDrop::into_inner({text})', bs, depth)
        if t.kind == 'uninit':
            return self.fold(t.to, f'{text}.assume_init()', bs, depth) if valid(t.to, bs) and t.to.kind in ('int', 'bool', 'char') else '1'
        parts = t.parts
        if t.kind == 'union':
            parts = [x for x in t.parts if valid(x[2], bs[:x[2].size])]
            parts = [rng.choice(parts)] if parts else []
        result = '3'
        for path, o, u in parts:
            result = f'm({result}, {self.fold(u, text + path, bs[o:o + u.size], depth)})'
        return result

    def show(self, t, text, bs):
        """Use a value that the expression gives."""
        if t.kind in ('bool', 'char') or t.kind == 'int' and t.size < 16:
            self.put(f'h = m(h, {text} as u64);')
        else:
            v = self.fresh('v')
            self.put(f'let {v}: {self.name(t)} = {text};')
            if t.size:
                self.put(f'h = m(h, {self.fold(t, v, bs)});')

    # Pointers

    def reach(self, p, o, u, mut=None):
        """A raw pointer to a `u` at the offset `o` of the storage, made from `p`."""
        rng, d, base, w = self.rng, o - p.offset, p.raw(), p.word()
        self.name(u)
        t, to, tag, place, inside = p.type, f'*{w} {u.name}', p.tag, None, False
        for at, target in p.targets:
            if p.store.live:
                tag = p.store.borrow(tag, at, target.size, p.mut, shared(target))
        whole_ = [('', 0, t, False)] * (p.kind == 'place' and t.kind != 'slice')
        for path, at, part, inside in whole_ + rng.sample(t.paths(), len(t.paths())):
            if at == d and part.name == u.name and rng.random() < 0.7:
                place = (p.short if p.short and path and rng.random() < 0.5 else p.place()) + path
                text = f'(&raw {w} {place})'
                if rng.random() < 0.2:
                    text = f'ptr::addr_of{"_mut" * p.mut}!({place})'
                elif t.kind in ('struct', 'tuple', 'union') and path.count('.') == 1 and '[' not in path and rng.random() < 0.2:
                    text = f'({base}.byte_add(mem::offset_of!({self.name(t)}, {path[1:]})) as {to})'
                break
        else:
            same = d == 0 and t.name == u.name
            ways = [base] * 12 if same else []
            if d == 0:
                ways += [f'NonNull::new_unchecked({base}).cast::<{u.name}>().as_ptr()'] * (p.mut and t.kind != 'slice' and rng.random() < 0.3)
                ways += [f'({base} as {to})'] * 3 + [f'{base}.cast::<{u.name}>()'] * (t.kind != 'slice')
            thin, unit = (f'({base} as *{w} {t.to.name})', t.to) if t.kind == 'slice' else (base, t)
            back = '' if unit.name == u.name else f' as {to}'
            if d or rng.random() < 0.2:
                for x, size, end in [(f'({base} as {to})', u.size, ''), (thin, unit.size, back), (f'({base} as *{w} u8)', 1, f' as {to}')]:
                    if size and d % size == 0:
                        k = d // size
                        ways += [f'({x}.{pre}{"add" if k >= 0 else "sub"}({abs(k)}){end})' for pre in ('', '', 'wrapping_')]
                        ways += [f'({x}.{pre}offset({k}){end})' for pre in ('', 'wrapping_')]
                        if p.mut and x == f'({base} as {to})' and k:
                            ways.append(f'NonNull::new_unchecked({x}).{"add" if k >= 0 else "sub"}({abs(k)}).as_ptr()')
                        extra = rng.randrange(1, 5)
                        ways.append(f'({x}.wrapping_add({max(k, 0) + extra}).wrapping_sub({max(k, 0) + extra - k}){end})')
                        if 0 <= o + size * extra <= p.store.size:
                            ways.append(f'({x}.offset({k + extra}).sub({extra}){end})')
                sign = 'add' if d >= 0 else 'sub'
                ways += [f'({thin}.{pre}byte_{sign}({abs(d)}){back})' for pre in ('', '', 'wrapping_')] + [f'({thin}.byte_offset({d}){back})']
                plus = f'{"+" if d >= 0 else "-"} {abs(d)}'
                if self.depth < 2 and p.store.live:
                    ways += [f'({thin}.map_addr(|a| a {plus}){back})', f'({thin}.with_addr({thin}.addr() {plus}){back})']
                    ways += [f'(({thin} as usize {plus}) as {to})'] * (len(ways) if self.numbers else 1)
            text = rng.choice(ways)
            if ' as usize ' in text:
                p.store.expose(tag)
                tag = ANY
        q = Pointer(text, 'raw', p.mut, u, p.store, o, tag, place)
        q.packed = inside
        if mut and not p.mut:
            q.text, q.mut, q.given_place = f'({q.text} as *mut {u.name})' if rng.random() < 0.5 else f'{q.text}.cast_mut()', True, None
        return q

    def good(self, how, p, u, o, count, aligned):
        """The operation is defined. `how`: `r` read a value, `w` write, `raw` read bytes, `ref` make a reference
        to a value, `at` only a pointer."""
        s, n = p.store, u.size * count
        if not p.fits(o, n, u.align if aligned else 1):
            return False
        if how == 'at':
            return True
        if how == 'w':
            return not s.readonly and s.access(p.tag, o, n, True, True)
        return s.access(p.tag, o, n, False, True) and (how == 'raw' or all(
            valid(u, s.bytes[o + i * u.size:o + (i + 1) * u.size]) for i in range(count)))

    def find(self, how, types=None, count=1, aligned=True, quiet=False, mut=False, where=None):
        """A pointer to a place where the operation is defined, or not if it is time for that."""
        rng = self.rng
        bad = self.armed and not quiet and not self.done
        pool = [p for p in self.pool if (p.store.live or bad) and (where is None or where(p))]
        if not pool:
            return None
        for _ in range(60):
            p = rng.choice(pool[-6:] if rng.random() < 0.5 else pool)
            s = p.store
            inside = [x for x in p.type.paths() if types is None or any(x[2].name == t.name for t in types)]
            if inside and rng.random() < 0.5:
                _, o, u, packed = rng.choice(inside)
                o += p.offset
            else:
                u = rng.choice(types or self.types)
                if p.type.kind != 'slice' and types is None and rng.random() < 0.25:
                    u = p.type
                step = u.align if aligned and rng.random() < 0.97 else 1
                room = s.size - u.size * count
                if bad and rng.random() < 0.3:
                    o = rng.choice([-step, room + step, room + u.size, s.size])
                elif room < 0:
                    continue
                else:
                    o = p.offset if rng.random() < 0.3 else rng.randrange(0, room // step + 1) * step
            if s.kind in ('rc', 'refcell') and not 0 <= o <= s.size - u.size * count:  # there is something else around it
                continue
            if s.align % u.align and aligned or u.size * count > 200 or how in ('r', 'w') and u.cells():
                continue
            fine = self.good(how, p, u, o, count, aligned)
            if how == 'r' and count == 1 and 0 <= o <= s.size - u.size:
                self.only_number |= only_number(u, s.bytes[o:o + u.size])
            if bad:
                there = s.bytes[max(o, 0):max(o + u.size * count, 0)]
                secret = any(isinstance(b, tuple) for b in there) and how != 'w' and u.kind != 'ptr'
                if how == 'r' and count == 1 and len(there) == u.size and limited(u, there):
                    continue
                if fine or secret or u.size * count == 0:
                    continue
                self.done = True
            elif not fine or how == 'r' and count == 1 and limited(u, s.bytes[o:o + u.size]):
                continue
            return self.reach(p, o, u, mut or how == 'w')
        return None

    def pattern(self, q, use, mut=False):
        """Use the place of `q` through a reference that a pattern makes; `use` has the name `X`."""
        if not q.given_place or q.packed or q.store.kind.startswith('static') or mut and not q.mut:
            return []
        x, word = self.fresh('x'), 'ref mut' if mut else 'ref'
        use = use.replace('X', x)
        return [f'{{ let {word} {x} = {q.place()}; {use} }}', f'match {q.place()} {{ {word} {x} => {{ {use} }} }}',
                f'match &{"mut " * mut}{q.place()} {{ {x} => {{ {use} }} }}']

    def bytes_at(self, q, count=1):
        bs = q.store.bytes[max(q.offset, 0):max(q.offset + q.type.size * count, 0)]
        return bs + [None] * (q.type.size * count - len(bs))

    def written(self, q, bs):
        s = q.store
        if s.live and 0 <= q.offset and q.offset + len(bs) <= s.size:
            s.access(q.tag, q.offset, len(bs), True)
            s.bytes[q.offset:q.offset + len(bs)] = bs

    def read(self, q, count=1):
        q.store.access(q.tag, q.offset, q.type.size * count, False)
        return self.bytes_at(q, count)

    # Operations: each returns whether there was a place for it.

    def new_storage(self):
        rng = self.rng
        kind = rng.choice(['local'] * 5 + ['box', 'box', 'boxed', 'alloc', 'alloc', 'alloc', 'static', 'static mut', 'vec', 'vec', 'uninit'])
        if self.theme in ('behind', 'retyped', 'methods') and rng.random() < 0.5:
            kind = 'vec'
        t = rng.choice(self.named + [rng.choice(self.types)])
        if self.theme == 'empty' and rng.random() < 0.6:
            t = rng.choice(EMPTY + [t for t in self.named if not t.size] * 3)
        elif not t.size and rng.random() < 0.6:
            return False
        name = self.name(t)
        if not t.size and rng.random() < 0.5:
            p, at = self.fresh('p'), t.align * rng.choice([1, 1, 2, 5])
            self.put(f'let mut {p}: *mut {name} = ' + rng.choice([f'{at} as *mut {name}', f'NonNull::<{name}>::dangling().as_ptr()',
                                                                 f'ptr::dangling_mut::<{name}>()', f'ptr::without_provenance_mut::<{name}>({at})']) + ';')
            self.add(Pointer(p, 'raw', True, t, Storage(p, 'bare', 0, t.align, []), 0))
            return True
        if kind in ('static', 'static mut'):
            pool, self.pool = self.pool, []
            if any(u.kind == 'ptr' for u in t.all()):
                self.pool = pool
                return False
            text, bs = self.value(t)
            self.pool = pool
            g = self.fresh('G')
            self.statics.append(f'{kind} {g}: {name} = {text};')
            s = Storage(g, kind, t.size, t.align, bs)
            s.readonly = kind == 'static'
            self.add(Pointer(g, 'place', kind != 'static', t, s, 0))
        elif kind == 'local':
            text, bs = self.value(t)
            x = self.fresh('x')
            self.put(f'let mut {x}: {name} = {text};')
            self.add(Pointer(x, 'place', True, t, Storage(x, kind, t.size, t.align, bs), 0))
        elif kind == 'uninit':
            x, u = self.fresh('x'), uninit(t)
            zero = rng.random() < 0.3 and not limited(u, [0] * t.size)
            self.put(f'let mut {x}: {self.name(u)} = MaybeUninit::{"zeroed" if zero else "uninit"}();')
            s = Storage(x, kind, t.size, t.align, [0 if zero else None] * t.size)
            self.add(Pointer(x, 'place', True, u, s, 0))
            p = self.fresh('p')
            self.put(f'let {p}: *mut {name} = {x}.as_mut_ptr();')
            self.add(Pointer(p, 'raw', True, t, s, 0, s.borrow(None, 0, t.size, True)))
        elif kind == 'box' and rng.random() < 0.25:
            p, n = self.fresh('p'), rng.choice([0, 0, 1, 2, 3] if 'zeroed boxes' not in OPEN or len(data(t)) == t.size else [1, 2, 3])
            if n * t.size > 80:
                return False
            how = f'Box::<[{name}]>::new_zeroed_slice({n})' if n else f'Box::<{name}>::new_zeroed()'
            self.put(f'let mut {p}: *mut {name} = Box::into_raw({how}) as *mut {name};')
            n = max(n, 1)
            self.add(Pointer(p, 'raw', True, t, Storage(p, kind, t.size * n, t.align, [0] * t.size * n), 0))
        elif kind == 'box':
            text, bs = self.value(t)
            p = self.fresh('p')
            self.put(f'let mut {p}: *mut {name} = Box::into_raw(Box::new({text}));')
            self.add(Pointer(p, 'raw', True, t, Storage(p, kind, t.size, t.align, bs), 0))
        elif kind == 'boxed':
            text, bs = self.value(t)
            b = self.fresh('b')
            self.put(f'let mut {b}: Box<{name}> = Box::new({text});')
            self.add(Pointer(f'(*{b})', 'place', True, t, Storage(b, kind, t.size, t.align, bs), 0))
        elif kind == 'vec':
            n = rng.randrange(1, 4)
            if t.size * n > 80:
                return False
            v, room = self.fresh('w'), n + rng.randrange(0, 3)
            values = [self.value(t) for _ in range(n)]
            if rng.random() < 0.5:
                self.put(f'let mut {v}: Vec<{name}> = vec![{", ".join(x for x, _ in values)}];')
                room = n
            else:
                self.put(f'let mut {v}: Vec<{name}> = Vec::with_capacity({room});')
                for x, _ in values:
                    self.put(f'{v}.push({x});')
            bs = [b for _, bs in values for b in bs] + [None] * ((room - n) * t.size)
            p = self.fresh('p')
            self.put(f'let mut {p}: *mut {name} = {v}.as_mut_ptr();')
            s = Storage(v, kind, t.size * room, t.align, bs)
            s.type, s.length, s.level = t, n, self.depth
            self.add(Pointer(p, 'raw', True, t, s, 0))
            if rng.random() < (0.9 if self.theme == 'behind' else 0.3):
                self.new_behind()
        else:
            n = rng.choice([1, 1, 2, 3])
            size, align = t.size * n, t.align
            if not 0 < size <= 80:
                return False
            l, p = self.fresh('l'), self.fresh('p')
            how = rng.randrange(3)
            if how == 0 and n == 1:
                layout = f'Layout::new::<{name}>()'
            elif how == 1:
                layout = f'Layout::array::<{name}>({n}).unwrap()'
            else:
                size, align = size + rng.choice([0, 0, 1, 4]), rng.choice([align, align, 8, 16])
                align = max(align, t.align)
                layout = f'Layout::from_size_align({size}, {align}).unwrap()'
            zero = rng.random() < 0.4
            self.put(f'let {l}: Layout = {layout};')
            self.put(f'let mut {p}: *mut {name} = alloc{"_zeroed" if zero else ""}({l}) as *mut {name};')
            s = Storage(p, 'alloc', size, align, [0 if zero else None] * size)
            s.layout = l
            q = Pointer(p, 'raw', True, t, s, 0)
            self.add(q)
            if not zero:
                for i in range(n):
                    if rng.random() < 0.8:
                        text, bs = self.value(t)
                        self.put(f'{p}.add({i}).write({text});' if i else f'*{p} = {text};')
                        s.bytes[i * t.size:(i + 1) * t.size] = bs
        return True

    def add(self, p):
        self.pool.append(p)
        if p.store not in self.stores:
            self.stores.append(p.store)

    def forget(self, owner):
        """The variable is moved or dropped."""
        self.pool = [p for p in self.pool if p.owner != owner]

    def new_behind(self):
        """A place behind an overloaded operator, `v[i]`, `v[a..b]` or `*m`: each time that it is used, `Index` or `Deref`
        reads all that is behind it, and gives a new reference to that."""
        rng = self.rng
        owners = [s for s in self.stores if s.live and (s.kind == 'vec' and s.level == self.depth or not self.depth and (
            s.kind == 'rc' and s.strong or s.kind == 'refcell' and s.guard))]
        if owners and rng.random() < 0.7:
            s = rng.choice(owners)
            t, owner, mut, o = s.type, None, True, 0
            if s.kind == 'vec' and not s.length:
                return False
            if s.kind == 'vec':
                owner = s.name
                n = s.length
                a, b = sorted(rng.sample(range(n + 1), 2))
                one = rng.random() < 0.7
                text = f'{s.name}[{a}]' if one else rng.choice([f'{s.name}[{a}..{b}]'] * 2 + [f'{s.name}[{a}..]'] * (b == n) + [f'{s.name}[..{b}]'] * (a == 0))
                target, t, o = slice_of(t, n), t if one else slice_of(t, b - a), a * t.size
            else:
                owner = rng.choice(s.strong) if s.kind == 'rc' else s.guard[1]
                target, text, mut = t, f'(*{owner})', s.kind != 'rc' and s.guard[0] == 'RefMut'
            p = Pointer(text, 'place', mut, t, s, o)
            p.owner, p.targets = owner, [(0, target)]
            p.short = owner if s.kind != 'vec' else None
        else:
            pool = [(p, path, o, t) for p in self.pool if p.store.live and p.type.kind != 'slice' and not p.store.kind.startswith('static')
                    for path, o, t, packed in [('', 0, p.type, False)] + p.type.paths()
                    if not packed and t.size and t.kind in ('manual', 'array') and p.fits(p.offset + o, t.size, t.align)]
            if not pool:
                return False
            p, path, o, t = rng.choice(pool)
            o += p.offset
            if not p.store.access(p.tag, o, t.size, False, True):
                return False
            if p.kind == 'raw':
                # The reference has to be written if the pointer is raw.
                base, first = f'(&{"mut " * p.mut}*{self.reach(p, o, t).text})', [(o, t)]
                base = f'(*{base})' if t.kind == 'manual' else base
            else:
                base, first = (p.text if p.kind == 'place' or path else p.place()) + path, []
            q = p
            if t.kind == 'manual':
                p = Pointer(f'(*{base})', 'place', q.mut, t.to, q.store, o, q.tag)
                p.short = base if base.isalnum() else None
            else:
                n = len(t.parts)
                a, b = sorted(rng.sample(range(n + 1), 2))
                p = Pointer(f'{base}[{a}..{b}]', 'place', q.mut, slice_of(t.to, b - a), q.store, o + a * t.to.size, q.tag)
            p.owner, p.targets = q.owner, q.targets + first + [(o, t)]
        self.name(p.type)
        self.pool.append(p)
        return True

    def new_pointer(self):
        rng = self.rng
        q = self.find('at', quiet=True)
        if not q:
            return False
        if self.name(q.type) and rng.random() < 0.12 and q.type.size and q.store.live:
            # To a slice
            n = rng.randrange(1, (q.store.size - q.offset) // q.type.size + 1)
            t = slice_of(q.type, n)
            text = rng.choice([f'ptr::slice_from_raw_parts{"_mut" * q.mut}({q.text}, {n})', f'{q.text} as *{q.word()} [{q.type.name}; {n}] as *{q.word()} {t.name}'])
            q = Pointer(text, 'raw', q.mut, t, q.store, q.offset, q.tag)
        p, text = self.fresh('p'), strip(q.text)
        if rng.random() < 0.3 and self.good('ref', q, q.type, q.offset, 1, True):
            ways = self.pattern(q, f'&raw {q.word()} *X', q.mut)
            if ways:
                text, q.tag = rng.choice(ways), q.store.borrow(q.tag, q.offset, q.type.size, q.mut, shared(q.type))
        self.put(f'let mut {p}: {q.rust_type()} = {text};')
        self.pool.append(Pointer(p, 'raw', q.mut, q.type, q.store, q.offset, q.tag))
        return True

    def new_reference(self):
        rng = self.rng
        mut = rng.random() < 0.55
        q = self.find('ref', self.cells if rng.random() < (0.5 if self.theme == 'numbers' else 0.3) else None, mut=mut, where=(lambda p: not p.store.readonly) if mut else None)
        if not q:
            return False
        self.name(q.type)
        r = self.fresh('r')
        t, text = q.type, None
        if rng.random() < 0.25 and t.size and q.store.live:
            bs = q.store.bytes[q.offset:]
            n = 0
            while (n + 1) * t.size <= len(bs) and valid(t, bs[n * t.size:(n + 1) * t.size]):
                n += 1
            n = rng.randrange(0, n + 1)
            if q.store.access(q.tag, q.offset, n * t.size, False, True):
                t = slice_of(t, n)
                text = f'std::slice::from_raw_parts{"_mut" * mut}({strip(q.text)}, {n})'
        text = text or f'&{"mut " * mut}*{q.text}'
        tag = q.store.borrow(q.tag, q.offset, t.size, mut, shared(t))
        p = Pointer(r, 'ref', mut, t, q.store, q.offset, tag)
        self.put(f'let {r}: {p.rust_type()} = {text};')
        self.pool.append(p)
        return True

    def do_read(self):
        rng = self.rng
        aligned = rng.random() < 0.75
        q = self.find('r', aligned=aligned)
        if not q:
            return False
        bs = copied(q.type, self.read(q)) if valid(q.type, self.bytes_at(q)) else self.read(q)
        e = q.text
        if not aligned:
            text = rng.choice([f'{e}.read_unaligned()', f'ptr::read_unaligned({strip(e)})'])
        else:
            text = rng.choice([q.place() if q.given_place else f'*{e}'] * 4 + self.pattern(q, '*X') + [
                f'{e}.read()', f'ptr::read({strip(e)})', f'{e}.read_volatile()', f'*&*{e}', f'mem::transmute_copy::<{q.type.name}, {q.type.name}>(&*{e})',
                f'(*{e}.cast::<MaybeUninit<{q.type.name}>>()).assume_init()', f'NonNull::new_unchecked({e} as *mut {q.type.name}).read()',
                f'*NonNull::new_unchecked({e} as *mut {q.type.name}).as_ref()',
                f'ManuallyDrop::into_inner(*({e} as *const ManuallyDrop<{q.type.name}>))'])
        self.show(q.type, text, bs)
        return True

    def do_write(self):
        rng = self.rng
        aligned = rng.random() < 0.75
        q = self.find('w', aligned=aligned)
        if not q:
            return False
        e, t = q.text, q.type
        old = self.bytes_at(q)
        r = rng.random()
        source = self.find('r', [t], quiet=True) if r < 0.25 else None
        if source:
            text, bs = f'*{source.text}', copied(t, self.read(source))
        else:
            text, bs = self.value(t)
        if not aligned:
            self.put(rng.choice([f'{e}.write_unaligned({text});', f'ptr::write_unaligned({strip(e)}, {text});']))
        elif valid(t, old) and not self.done and rng.random() < 0.2:
            old = copied(t, self.read(q))
            self.show(t, rng.choice([f'{e}.replace({text})', f'ptr::replace({strip(e)}, {text})', f'mem::replace(&mut *{e}, {text})']), old)
        else:
            place, y = q.place() if q.given_place else f'*{e}', self.fresh('y')
            self.put(rng.choice([f'{place} = {text};'] * 4 + [
                f'{{ let {y}: {t.name} = {text}; {use} }}' for use in self.pattern(q, f'*X = {y};', True)] + [
                f'{e}.write({text});', f'ptr::write({strip(e)}, {text});', f'{e}.write_volatile({text});',
                f'NonNull::new_unchecked({e}).write({text});', f'*NonNull::new_unchecked({e}).as_mut() = {text};']))
        self.written(q, bs)
        return True

    def do_update(self):
        q = self.find('r', list(INTS.values()), mut=True)
        if not q or not self.done and not self.good('w', q, q.type, q.offset, 1, True):
            return False
        t, k = q.type, self.rng.randrange(1, 100)
        place = q.place() if q.given_place else f'*{q.text}'
        n, other = number(self.bytes_at(q)), None
        if self.rng.random() < 0.5:
            self.put(f'{place} = ({place}).wrapping_add({k});')
            new = lambda: (n + k) % (1 << 8 * t.size)
        else:
            other = self.find('r', [t], quiet=True) if self.rng.random() < 0.5 else None
            if other:
                k = number(self.read(other))
            self.put(f'{place} ^= {(other.given_place or "*" + other.text) if other else k};')
            new = lambda: n ^ k
        if n is not None:
            self.read(q)
            self.written(q, list(new().to_bytes(t.size, 'little')))
        return True

    def do_copy(self):
        rng = self.rng
        n = rng.randrange(1, 4)
        types = [t for t in self.types if t.size]
        p = self.find('raw', types, n)
        if not p:
            return False
        q = self.find('w', [p.type], n)
        if not q:
            return self.done
        apart = p.store is not q.store or p.offset + p.type.size * n <= q.offset or q.offset + p.type.size * n <= p.offset
        a, b = strip(p.text), strip(q.text)
        a = a if not p.mut or rng.random() < 0.5 else f'{p.text} as *const {p.type.name}'
        ways = [f'ptr::copy({a}, {b}, {n});', f'{p.text}.copy_to({b}, {n});', f'{q.text}.copy_from({a}, {n});']
        if apart or self.armed and not self.done and rng.random() < 0.3:
            self.done = self.done or not apart
            ways = ways[:1] + [f'ptr::copy_nonoverlapping({a}, {b}, {n});'] * 3 + [
                f'{p.text}.copy_to_nonoverlapping({b}, {n});', f'{q.text}.copy_from_nonoverlapping({a}, {n});']
        self.put(rng.choice(ways[1:] if not apart and self.done else ways))
        self.written(q, self.read(p, n))
        return True

    def do_swap(self):
        rng = self.rng
        n = rng.choice([1, 1, 2])
        types = [t for t in self.types if t.size]
        p = self.find('w', types, n)
        if not p:
            return False
        q = self.find('w', [p.type], n)
        if not q:
            return self.done
        size = p.type.size
        apart = p.store is not q.store or p.offset + size * n <= q.offset or q.offset + size * n <= p.offset
        if not apart and n > 1:
            return self.done
        a, b = strip(p.text), strip(q.text)
        x, y = self.bytes_at(p, n), self.bytes_at(q, n)
        ways = [f'ptr::swap_nonoverlapping({a}, {b}, {n});'] * apart
        if n == 1:
            ways += [f'ptr::swap({a}, {b});', f'{p.text}.swap({b});']
            if apart and valid(p.type, x) and valid(p.type, y):
                ways += [f'mem::swap(&mut *{p.text}, &mut *{q.text});'] * 2
        text = rng.choice(ways)
        if text.startswith('mem::'):  # it moves values
            x, y = [copied(p.type, z) for z in (x, y)]
        self.put(text)
        self.read(p, n), self.read(q, n)
        self.written(p, y)
        self.written(q, x)
        return True

    def do_fill(self):
        rng = self.rng
        n = rng.randrange(1, 4)
        q = self.find('w', [t for t in self.types if t.size], n)
        if not q or q.offset % q.type.align:  # Miri does not look at the alignment here
            return False
        b = rng.choice([0, 0, 1, 1, 255, rng.randrange(256)])
        self.put(rng.choice([f'ptr::write_bytes({strip(q.text)}, {b}, {n});', f'{q.text}.write_bytes({b}, {n});']))
        self.written(q, [b] * (q.type.size * n))
        return True

    def do_loop(self):
        rng, r, i = self.rng, self.rng.random(), self.fresh('i')
        small = [INTS[n] for n in ('u8', 'u8', 'i8', 'u16', 'u32', 'i64')]
        n = rng.randrange(2, 9)
        if r < 0.45:
            # A copy of the bytes
            unit = rng.choice([U8, uninit(U8), uninit(U8), uninit(U8)])
            p = self.find('r', [unit], n)
            q = p and self.find('w', [unit], n)
            if not p or not q or not self.done and p.store is q.store and abs(p.offset - q.offset) < n:
                return self.done and bool(p) and self.put(f'h = m(h, {"*" + p.text + " as u64" if unit is U8 else "1"});') is None
            a, b = self.fresh('s'), self.fresh('d')
            self.put(f'let {a}: *{p.word()} {unit.name} = {strip(p.text)};')
            self.put(f'let {b}: *mut {unit.name} = {strip(q.text)};')
            self.put(f'for {i} in 0..{n} {{ *{b}.add({i}) = *{a}.add({i}); }}')
            self.written(q, self.read(p, n))
        elif r < 0.75:
            n = rng.randrange(2, 5)
            p = self.find('r', small, n)
            if not p:
                return False
            t = p.type
            a, e = self.fresh('s'), self.fresh('e')
            self.put(f'let mut {a}: *{p.word()} {t.name} = {strip(p.text)};')
            if rng.random() < 0.5:
                self.put(f'for {i} in 0..{n} {{ h = m(h, *{a}.add({i}) as u64); }}')
            else:
                self.put(f'let {e}: *{p.word()} {t.name} = {a}.add({n});')
                self.put(f'while {a} {rng.choice(["!=", "<"])} {e} {{ h = m(h, *{a} as u64); {a} = {a}.add(1); }}')
            self.read(p, n)
        else:
            n = rng.randrange(2, 5)
            q = self.find('w', small, n)
            if not q:
                return False
            t, c, k = q.type, rng.randrange(100), rng.randrange(1, 9)
            a = self.fresh('d')
            self.put(f'let {a}: *mut {t.name} = {strip(q.text)};')
            if rng.random() < 0.6:
                self.put(f'for {i} in 0..{n} {{ *{a}.add({i}) = ({i} * {k} + {c}) as {t.name}; }}')
            else:
                x = self.fresh('x')
                self.put(f'for {i} in 0..{n} {{ let {x}: &mut {t.name} = &mut *{a}.add({i}); *{x} = ({i} * {k} + {c}) as {t.name}; }}')
            self.written(q, [b for j in range(n) for b in ((j * k + c) % (1 << 8 * t.size)).to_bytes(t.size, 'little')])
        return True

    def do_transmute(self):
        """A value, or one from the memory, as one of another type of the same size."""
        rng = self.rng
        q = self.find('r', [t for t in self.types if t.size], quiet=True) if rng.random() < 0.6 else None
        if q:
            t, bs, text = q.type, None, f'*{q.text}'
        else:
            t = rng.choice([t for t in self.types if t.size])
            text, bs = self.value(t)
        others = [u for u in self.types if u.size == t.size and u.name != t.name] + [
            array(u, t.size // u.size) for u in (U8, U8, INTS['u16'], INTS['u32'], uninit(U8)) if t.size % u.size == 0]
        u = rng.choice(others)
        old = copied(t, bs or self.bytes_at(q))
        if valid(u, old) == (self.armed and not self.done) or any(isinstance(b, tuple) for b in old) and any(
                v.kind != 'ptr' and not v.uses for v in u.all()):
            return False
        self.done = self.done or not valid(u, old)
        if q:
            self.read(q)
        new = copied(u, old) if valid(u, old) else old
        self.name(u), self.name(t)
        r = rng.random()
        if r < 0.7:
            text = f'mem::transmute::<{t.name}, {u.name}>({text})'
        else:
            v = self.fresh('v')
            self.put(f'let {v}: {t.name} = {text};')
            text = f'mem::transmute_copy::<{t.name}, {u.name}>(&{v})'
        if rng.random() < 0.5 and not self.done:
            x = self.fresh('x')
            self.put(f'let mut {x}: {u.name} = {text};')
            self.add(Pointer(x, 'place', True, u, Storage(x, 'local', u.size, u.align, new), 0))
        else:
            self.show(u, text, new)
        return True

    def do_bytes(self):
        """`to_ne_bytes` and `from_ne_bytes`"""
        rng, t = self.rng, self.rng.choice(list(INTS.values()))
        a = array(U8, t.size)
        if rng.random() < 0.5:
            q = self.find('r', [t])
            if not q:
                return False
            x = self.fresh('x')
            self.put(f'let mut {x}: {a.name} = (*{q.text}).to_ne_bytes();')
            self.add(Pointer(x, 'place', True, a, Storage(x, 'local', t.size, 1, self.read(q)), 0))
        else:
            q = self.find('r', [a])
            if not q:
                return False
            self.show(t, f'{t.name}::from_ne_bytes(*{q.text})', self.read(q))
        return True

    def do_pointer_bytes(self):
        """A byte or a `u16` of a pointer is read as a number. What it is depends on the address, so it is only
        compared with itself, or nothing of it is used."""
        rng = self.rng
        there = lambda: [(p, o) for p in self.pool if p.store.live for o, b in enumerate(p.store.bytes) if isinstance(b, tuple)]
        places = there()
        targets = [p for p in self.pool if p.store.live and p.type.size]
        if targets and (not places or rng.random() < 0.3):
            to = rng.choice(targets)
            ref = rng.random() < 0.3
            t = pointer(to.type, to.mut and not ref and rng.random() < 0.7, ref)
            text, bs = self.value(t)
            x, name = self.fresh('x'), self.name(t)
            self.put(f'let mut {x}: {name} = {text};')
            self.add(Pointer(x, 'place', True, t, Storage(x, 'local', t.size, 8, bs), 0))
            places = there()
        rng.shuffle(places)
        for p, o in places[:20]:
            t = rng.choice([U8, U8, INTS['u16']])
            o -= rng.randrange(t.size)
            s = p.store
            if o < 0 or o + t.size > s.size or any(b is None for b in s.bytes[o:o + t.size]) or not s.access(p.tag, o, t.size, False, True):
                continue
            aligned = o % t.align == 0 and s.align % t.align == 0
            q = self.reach(p, o, t)
            texts = [f'{q.text}.read_unaligned()', f'ptr::read_unaligned({strip(q.text)})'] + [f'*{q.text}', f'{q.text}.read()', f'ptr::read({strip(q.text)})'] * 2 * aligned
            if t is U8:
                texts += [f'ptr::read({q.text} as *const MaybeUninit<u8>).assume_init()', f'(*({q.text} as *const [u8; 1]))[0]']
            a, b, x = rng.choice(texts), rng.choice(texts), self.fresh('x')
            self.put(rng.choice([f'h = m(h, ({a} & 0) as u64);', f'h = m(h, ({a} == {b}) as u64);', f'let {x}: {t.name} = {a}; h = m(h, ({x} ^ {b}) as u64);',
                                 f'let {x}: {t.name} = {a}; h = m(h, ({x} as u64) & 0);']))
            s.access(q.tag, o, t.size, False)
            return True
        return False

    def do_zeroed(self):
        rng = self.rng
        t = rng.choice([t for t in self.types if t.size and not limited(t, [0] * t.size)])
        if valid(t, [0] * t.size) == (self.armed and not self.done):
            return False
        self.done = self.done or not valid(t, [0] * t.size)
        self.show(t, rng.choice([f'mem::zeroed::<{self.name(t)}>()', f'MaybeUninit::<{self.name(t)}>::zeroed().assume_init()']),
                  copied(t, [0] * t.size) if not self.done else [0] * t.size)
        return True

    def do_compare(self):
        rng = self.rng
        pool = [p for p in self.pool if p.store.live]
        if not pool:
            return False
        p = rng.choice(pool)
        u = rng.choice([t for t in self.types if t.size and t.size <= p.store.size] or [U8])
        s, places = p.store, p.store.size // u.size
        i, j = rng.randrange(places + 1) * u.size, rng.randrange(places + 1) * u.size
        a = self.reach(p, i, u)
        q = rng.choice([x for x in pool if x.store is s])
        b = self.reach(q, j, u)
        c = b if b.mut == a.mut else Pointer(f'({b.text} as *{a.word()} {u.name})', 'raw', a.mut, u, s, j)
        ways = [f'{a.text}.offset_from({c.text}) as u64', f'(({a.text}{thin(u)}) {rng.choice(["==", "!=", "<", "<=", ">", ">="])} {c.text}{thin(u)}) as u64',
                f'{a.text}.byte_offset_from({b.text}) as u64', f'({a.text}.addr()).wrapping_sub({b.text}.addr()) as u64',
                f'({a.text} as usize).wrapping_sub({b.text} as usize) as u64', f'({a.text} as usize % {s.align}) as u64',
                f'({a.text}.addr() & {s.align - 1}) as u64', f'ptr::eq({a.text}{thin(u)}, {b.text}{thin(u)}) as u64', f'{a.text}.is_null() as u64']
        if s.align % u.align == 0:
            ways.append(f'{a.text}.is_aligned() as u64')
        if i >= j:
            ways += [f'{a.text}.offset_from_unsigned({c.text}) as u64', f'{a.text}.byte_offset_from_unsigned({c.text}) as u64']
        elif self.armed and not self.done and rng.random() < 0.3:
            self.put(f'h = m(h, {a.text}.{rng.choice(["offset_from_unsigned", "byte_offset_from_unsigned"])}({c.text}) as u64);')
            self.done = True
            return True
        if self.armed and not self.done:
            other = [x for x in self.pool if x.store is not s]
            if not other or not s.size:
                return False
            x = self.reach(rng.choice(other), 0, u)
            ways = [f'{a.text}.offset_from({x.text} as *const {u.name}) as u64']
            self.done = True
        way = rng.choice(ways)
        if ' as usize' in way:
            s.expose(a.tag)
            s.expose(b.tag)
        self.put(f'h = m(h, {way});')
        return True

    def do_slice(self):
        """The methods of a slice in the pool"""
        rng = self.rng
        pool = [p for p in self.pool if p.type.kind == 'slice' and p.kind == 'ref' and p.type.count and p.store.live]
        if not pool:
            return False
        p = rng.choice(pool)
        t, n, s = p.type.to, p.type.count, p.store
        bs = s.bytes[p.offset:p.offset + p.type.size]
        if not s.access(p.tag, p.offset, p.type.size, False, True) or not all(
                valid(t, bs[i * t.size:(i + 1) * t.size]) for i in range(n)):
            return False
        r, i, j = rng.random(), rng.randrange(n), rng.randrange(n)
        simple = t.kind in ('int', 'bool', 'char') and t.size < 16
        if r < 0.25 or not simple and not p.mut:
            self.put(f'h = m(h, {p.text}.len() as u64);')
        elif r < 0.5 and simple:
            x = self.fresh('x')
            self.put(f'for {x} in {p.text}{".iter()"} {{ h = m(h, *{x} as u64); }}')
            s.access(p.tag, p.offset, p.type.size, False)
        elif p.mut and s.access(p.tag, p.offset, p.type.size, True, True):
            self.put(f'{p.text}.swap({i}, {j});')
            parts = [bs[k * t.size:(k + 1) * t.size] for k in range(n)]
            parts[i], parts[j] = parts[j], parts[i]
            s.access(p.tag, p.offset, p.type.size, True)
            for k in (i, j):
                s.bytes[p.offset + k * t.size:p.offset + (k + 1) * t.size] = parts[k]
        else:
            return False
        return True

    def do_split(self):
        """Parts of a slice, each behind a new reference"""
        rng = self.rng
        pool = [(p, mut) for p in self.pool if p.type.kind == 'slice' and p.store.live for mut in [p.mut and (p.kind == 'ref' or rng.random() < 0.5)]
                if p.store.access(p.tag, p.offset, p.type.size, mut, True)]
        if not pool:
            return False
        p, mut = rng.choice(pool)
        t, n = p.type.to, p.type.count
        k, m, w = rng.randrange(n + 1), rng.randrange(1, max(n, 1) + 1), '_mut' * mut
        self.name(t)
        two = [(f'split_at{w}({k})', (slice_of(t, k), 0), (slice_of(t, n - k), k))] * 3 + [
            (f'split_at{w}_checked({k}).unwrap()', (slice_of(t, k), 0), (slice_of(t, n - k), k)),
            (f'as_chunks{w}::<{m}>()', (slice_of(array(t, m), n // m), 0), (slice_of(t, n % m), n // m * m))]
        one = [(f'get{w}({k}..).unwrap()', (slice_of(t, n - k), k)), (f'get_unchecked{w}(..{k})', (slice_of(t, k), 0))]
        if n:
            i = rng.randrange(n)
            two += [(f'split_first{w}().unwrap()', (t, 0), (slice_of(t, n - 1), 1)), (f'split_last{w}().unwrap()', (t, n - 1), (slice_of(t, n - 1), 0))] * 2
            one += [(f'first_chunk{w}::<{m}>().unwrap()', (array(t, m), 0))] * 2 + [(f'first_chunk{w}::<{m}>().unwrap()', (array(t, m), 0)), (f'as{w}_array::<{n}>().unwrap()', (array(t, n), 0)),
                    (f'first{w}().unwrap()', (t, 0)), (f'last{w}().unwrap()', (t, n - 1)), (f'get{w}({i}).unwrap()', (t, i)), (f'get_unchecked{w}({i})', (t, i))]
        how, *parts = rng.choice(two if rng.random() < 0.7 else one)
        whole_, new = p.store.borrow(p.tag, p.offset, p.type.size, mut, shared(p.type)), []
        for u, at in parts:
            self.name(u)
            at = p.offset + at * t.size
            new.append(Pointer(self.fresh('r'), 'ref', mut, u, p.store, at, p.store.borrow(whole_, at, u.size, mut, shared(u))))
        left, right = [x.text for x in new], [x.rust_type() for x in new]
        base = p.text if p.kind == 'ref' and not p.mut and rng.random() < 0.5 else f'(&{"mut " * mut}*{p.raw()})'
        self.put(f'let ({", ".join(left)}): ({", ".join(right)}) = {base}.{how};' if len(new) > 1 else f'let {left[0]}: {right[0]} = {base}.{how};')
        self.pool += new
        return True

    def do_slices(self):
        """A slice gets the values of another one."""
        rng = self.rng
        n = rng.randrange(1, 4)
        types = [t for t in self.types if t.size and not t.cells()]
        how = rng.choice(['copy_from_slice', 'write_copy_of_slice', 'write_copy_of_slice', 'swap_with_slice', 'swap_with_slice', 'copy_within', 'reverse', 'fill'])
        q = self.find('w' if how in ('swap_with_slice', 'copy_within', 'reverse', 'fill') else 'r', types, n)
        if not q:
            return False
        t = q.type
        name, size = self.name(t), t.size
        old = self.bytes_at(q, n)
        values = [old[i * size:(i + 1) * size] for i in range(n)]
        if how in ('swap_with_slice', 'copy_within', 'reverse', 'fill') and not all(valid(t, x) for x in values) or any(limited(t, x) for x in values):
            return self.done
        slice_ = lambda x, mut, u=name: f'&{"mut " * mut}*ptr::slice_from_raw_parts{"_mut" * mut}({strip(x.text)}{f" as *mut {u}" * (u != name)}, {n})'
        if how in ('copy_within', 'reverse', 'fill'):
            i, k = sorted(rng.sample(range(n + 1), 2))
            to = rng.randrange(n - (k - i) + 1)
            text, bs = self.value(t)
            if how == 'copy_within':
                values = values[:to] + values[i:k] + values[to + k - i:]
            values = values[::-1] if how == 'reverse' else [bs] * n if how == 'fill' else values
            self.put(f'({slice_(q, True)}).' + {'copy_within': f'copy_within({i}..{k}, {to})', 'reverse': 'reverse()', 'fill': f'fill({text})'}[how] + ';')
            self.read(q, n)
            self.written(q, [b for x in values for b in x])
            return True
        p = self.find('w', [t], n)
        if not p or p.store is q.store and p.offset < q.offset + size * n and q.offset < p.offset + size * n:
            return self.done
        if how == 'swap_with_slice':
            there = self.bytes_at(p, n)
            if not all(valid(t, there[i * size:(i + 1) * size]) for i in range(n)):
                return self.done
            self.put(f'({slice_(p, True)}).swap_with_slice({slice_(q, True)});')
            self.read(p, n), self.read(q, n)
            self.written(p, old)
            self.written(q, there)
        elif how == 'copy_from_slice':
            there = self.bytes_at(p, n)
            if not all(valid(t, there[i * size:(i + 1) * size]) for i in range(n)):
                return self.done
            self.put(f'({slice_(p, True)}).copy_from_slice({slice_(q, False)});')
            self.written(p, self.read(q, n))
        else:
            r = self.fresh('r')
            self.name(uninit(t))
            self.put(f'let {r}: &mut [{name}] = ({slice_(p, True, uninit(t).name)}).write_copy_of_slice({slice_(q, False)});')
            self.written(p, self.read(q, n))
            if p.store.live and not self.done:
                self.pool.append(Pointer(r, 'ref', True, slice_of(t, n), p.store, p.offset, p.store.borrow(p.tag, p.offset, size * n, True)))
        return True

    def do_atomic(self):
        """A pointer is kept in an atomic variable, and moved there."""
        rng = self.rng
        pool = [p for p in self.pool if p.store.live and p.type.kind != 'slice' and 0 <= p.offset <= p.store.size and p.type.size]
        if not pool:
            return False
        p = rng.choice(pool)
        s, t, o = p.store, p.type, p.offset
        name, text = self.name(t), p.raw() if p.mut else f'{p.raw()}.cast_mut()'
        a = self.fresh('a')
        self.put(f'let {a}: AtomicPtr<{name}> = AtomicPtr::new({strip(text) if p.mut else text});')
        for _ in range(rng.randrange(1, 4)):
            order, low = rng.choice(['Ordering::Relaxed', 'Ordering::SeqCst']), o % s.align
            k, d, bits = rng.randrange(4), rng.randrange(9), rng.randrange(s.align)
            ways = [(f'fetch_ptr_add({k}', o + k * t.size), (f'fetch_ptr_sub({k}', o - k * t.size), (f'fetch_byte_add({d}', o + d), (f'fetch_byte_sub({d}', o - d),
                    (f'fetch_or({bits}', o - low + (low | bits)), (f'fetch_xor({bits}', o - low + (low ^ bits)), (f'fetch_and(!{bits}', o - low + (low & ~bits)), (f'swap({text}', p.offset)]
            how, new = rng.choice([w for w in ways if 0 <= w[1] <= s.size])
            old = f'{text}.wrapping_byte_offset({o - p.offset})' if o != p.offset else text
            self.put(f'h = m(h, ({a}.{how}, {order}){thin(t)} == {old}{thin(t)}) as u64);' if rng.random() < 0.4 else f'{a}.{how}, {order});')
            o = new
        if rng.random() < 0.2 and not thin(t):
            there = f'{text}.wrapping_byte_offset({o - p.offset})'
            self.put(f'h = m(h, {a}.compare_exchange({rng.choice([there, text])}, {text}, Ordering::SeqCst, Ordering::Relaxed).is_ok() as u64);' if o == p.offset else
                     f'h = m(h, {a}.compare_exchange({there}, {text}, Ordering::SeqCst, Ordering::Relaxed).is_ok() as u64);')
            o = p.offset
        q = self.fresh('p')
        out = rng.choice(['load(Ordering::Relaxed)', 'load(Ordering::SeqCst)', 'into_inner()']) + '.cast_const()' * (not p.mut)
        self.put(f'let {q}: *{p.word()} {name} = {a}.{out};')
        if s.align % t.align == 0:
            self.pool.append(Pointer(q, 'raw', p.mut, t, s, o, p.tag))
        return True

    def do_stored_function(self):
        """A pointer to anything is a function pointer for a while; it is not called or cast, only copied."""
        rng = self.rng
        f, g = self.fresh('f'), self.fresh('f')
        kind = rng.choice(['fn()', 'fn(u8) -> u8', 'unsafe fn(&u8)', 'extern "C" fn(u32)'])
        if self.armed and rng.random() < 0.5:
            pool = [p for p in self.pool if p.kind != 'place' and p.type.kind != 'slice' and p.store.size and p.store.live]
            some = f'mem::transmute::<*const u8, fn()>({rng.choice(pool).raw()} as *const u8)' if pool and rng.random() < 0.5 else f'mem::transmute::<usize, fn()>(id({rng.choice([0, 1, 16])}))'
            self.put(f'let {f}: fn() = {some};')
            self.put(f'{f}();' if 'casts of functions' in OPEN or rng.random() < 0.5 else rng.choice([
                f'h = m(h, ({f} as usize > 0) as u64);', f'let {g}: unsafe fn() = {f};', f'h = m(h, ptr::fn_addr_eq({f}, {f}) as u64);']))
            self.done = True
            return True
        if rng.random() < 0.25:
            n = rng.choice([0, 1, 5, 4096])
            self.put(f'let {f}: Option<{kind}> = mem::transmute::<usize, Option<{kind}>>(id({n}));')
            self.put(f'let {g}: Option<{kind}> = {f};')
            self.put(f'h = m(h, {g}.is_some() as u64 * 5000 + mem::transmute::<Option<{kind}>, usize>({rng.choice([f, g])}) as u64);')
            return True
        pool = [p for p in self.pool if p.store.size and p.type.kind != 'slice']
        if not pool:
            return False
        p = rng.choice(pool)
        name, q = self.name(p.type), self.fresh('p')
        self.put(f'let {f}: {kind} = mem::transmute::<*{p.word()} {name}, {kind}>({strip(p.raw())});')
        copy = rng.choice([f'{f}', f'Some({f}).unwrap()', f'(&raw const {f}).read()', f'*&{f}', f'mem::transmute_copy::<{kind}, {kind}>(&{f})', f'MaybeUninit::new({f}).assume_init()'])
        self.put(f'let {g}: {kind} = {copy};')
        self.put(f'let {q}: *{p.word()} {name} = mem::transmute::<{kind}, *{p.word()} {name}>({rng.choice([f, g])});')
        self.pool.append(Pointer(q, 'raw', p.mut, p.type, p.store, p.offset, p.tag))
        return True

    def do_cell(self):
        """A cell behind a shared reference"""
        rng = self.rng
        pool = [(p, path, o, t) for p in self.pool if p.kind == 'ref' and p.store.live and p.type.cells() for path, o, t in
                ([('', 0, p.type)] if p.type.kind == 'cell' else [(a, o, t.to if t.kind == 'manual' else t) for a, o, t, _ in p.type.paths()
                                                                  if (t.to if t.kind == 'manual' else t).kind == 'cell'])]
        if not pool:
            return False
        p, path, o, c = rng.choice(pool)
        t, s, o, place = c.to, p.store, o + p.offset, p.text + path
        bs = s.bytes[o:o + t.size]
        r = rng.random()
        if r < 0.3:
            x = self.fresh('p')
            self.put(f'let mut {x}: *mut {self.name(t)} = {place}.{"get" if c.name[0] == "U" else "as_ptr"}();')
            self.pool.append(Pointer(x, 'raw', True, t, s, o, p.tag))
            return True
        write = r > 0.6
        if s.readonly and write or not s.access(p.tag, o, t.size, write, True) or not valid(t, bs):
            return False
        value, new = self.value(t)
        if p.mut and p.text in value:
            return False
        if c.name[0] == 'U':
            self.put(f'*{place}.get() = {value};') if write else self.show(t, f'*{place}.get()', bs)
        elif write and rng.random() < 0.6:
            self.put(f'{place}.set({value});')
        else:
            self.show(t, f'{place}.replace({value})' if write else f'{place}.get()', bs)
        s.access(p.tag, o, t.size, write)
        if write:
            s.bytes[o:o + t.size] = new
        return True

    def new_counted(self):
        """An `Rc` or a `RefCell`, whose content is also reached by raw pointers"""
        rng = self.rng
        if self.depth:
            return False
        t = rng.choice([t for t in self.types if t.size])
        if self.theme in ('behind', 'parts') and rng.random() < 0.7:
            t = rng.choice([t for t in self.types if t.size and t.parts] or [t])
        (text, bs), name, p = self.value(t), self.name(t), self.fresh('p')
        kind = rng.choice(['rc', 'refcell'] + ['refcell'] * (self.theme == 'behind') + ['refcell'] * 3 * (self.theme == 'parts') + ['rc'] * 3 * (self.theme == 'retyped'))
        x = self.fresh('a' if kind == 'rc' else 'c')
        s = Storage(x, kind, t.size, t.align, bs)
        s.type = t
        if kind == 'rc':
            s.strong = [x]
            self.put(f'let mut {x}: Rc<{name}> = Rc::new({text});')
            self.put(f'let mut {p}: *const {name} = Rc::as_ptr(&{x});')
        else:
            self.put(f'let mut {x}: RefCell<{name}> = RefCell::new({text});')
            self.put(f'let mut {p}: *mut {name} = {x}.as_ptr();')
        self.add(Pointer(p, 'raw', kind != 'rc', t, s, 0))
        if self.theme == 'behind':
            if kind == 'rc':
                self.new_behind()
            else:
                self.do_refcell(s)
        return True

    def do_counted(self):
        rng = self.rng
        pool = [s for s in self.stores if s.kind in ('rc', 'refcell') and s.live]
        if not pool or self.depth:
            return False
        s = rng.choice(pool)
        if s.mapped or s.kind == 'refcell' and rng.random() < 0.3:
            return self.do_mapped(s)
        return self.do_rc(s) if s.kind == 'rc' else self.do_refcell(s)

    def do_guards(self):
        pool = [s for s in self.stores if s.kind == 'refcell' and s.live]
        return not self.depth and (self.do_mapped(self.rng.choice(pool)) if pool and self.rng.random() < 0.9 else self.new_counted())

    def do_mapped(self, s):
        """Guards for parts of what is in a `RefCell`"""
        rng, c = self.rng, s.name
        if s.mapped and rng.random() < 0.6:
            # Use one of them.
            i = rng.randrange(len(s.mapped))
            kind, g, t, o, tag = s.mapped[i]
            bs, r = s.bytes[o:o + t.size], rng.random()
            if r < 0.2:
                self.put(f'drop({g});')
                self.forget(g)
                del s.mapped[i]
            elif r < 0.3:
                self.put(f'h = m(h, {c}.try_borrow{rng.choice(["", "_mut"])}().is_err() as u64);')
            elif r < 0.55 and kind == 'RefMut' and s.access(tag, o, t.size, True, True):
                value, bs = self.value(t)
                self.put(f'*{g} = {value};')
                s.access(tag, o, t.size, True)
                s.bytes[o:o + t.size] = bs
            elif r < 0.8 and kind == 'Ref':
                b = self.fresh('g')
                self.put(f'let mut {b}: Ref<{t.name}> = Ref::clone(&{g});')
                s.mapped.append((kind, b, t, o, tag))
                self.behind_guard(s, *s.mapped[-1])
            elif valid(t, bs) and not limited(t, bs) and not t.cells() and s.access(tag, o, t.size, False, True):
                self.show(t, f'*{g}', bs)
                s.access(tag, o, t.size, False)
            else:
                return False
            return True
        if s.mapped:
            i = rng.randrange(len(s.mapped))
            kind, g, t, start, tag = s.mapped[i]
        else:
            i, t, start, tag = None, s.type, 0, None
            kind, g = s.guard or (rng.choice(['Ref', 'RefMut', 'RefMut']), None)
        mut = kind == 'RefMut'
        parts = [(path, start + o, u) for path, o, u, packed in t.paths() if not packed and u.size] + [('', start, t)]
        path, o, u = rng.choice(parts)
        if not s.access(tag, start, t.size, False, True):
            return False
        if i is not None:
            del s.mapped[i]
        self.name(u)
        s.guard, x, b, word = None, self.fresh('x'), self.fresh('g'), '&mut ' if mut else '&'
        if g:
            self.forget(g)
        g = g or f'{c}.borrow{"_mut" * mut}()'
        make = lambda path: f'{word}{x}{path}' if path else x
        tag = s.borrow(tag, start, t.size, mut, shared(t))
        others = [(path2, o2, u2) for path2, o2, u2 in parts if path and path2 and (o2 >= o + u.size or o2 + u2.size <= o) and t.kind != 'union']
        others = [y for y in others if not any(v.kind == 'union' for v in t.all()) and not ('[' in y[0] and '[' in path)]
        r = rng.random() if others else rng.uniform(0.4, 1)
        if r < 0.5 and others:
            path2, o2, u2 = rng.choice(others)
            d = self.fresh('g')
            self.name(u2)
            self.put(f'let (mut {b}, mut {d}): ({kind}<{u.name}>, {kind}<{u2.name}>) = {kind}::map_split({g}, |{x}| ({make(path)}, {make(path2)}));')
            s.mapped.append((kind, d, u2, o2, s.borrow(tag, o2, u2.size, mut, shared(u2))))
            self.behind_guard(s, *s.mapped[-1])
        elif r < 0.6:
            self.put(f'let mut {b}: {kind}<{u.name}> = {kind}::filter_map({g}, |{x}| Some({make(path)})).ok().unwrap();')
        elif r < 0.7:
            o, u = start, t
            self.put(f'let mut {b}: {kind}<{t.name}> = {kind}::filter_map({g}, |{x}| if h % 2 < 5 {{ None }} else {{ Some({x}) }}).err().unwrap();')
        else:
            self.put(f'let mut {b}: {kind}<{u.name}> = {kind}::map({g}, |{x}| {make(path)});')
        s.mapped.append((kind, b, u, o, s.borrow(tag, o, u.size, mut, shared(u))))
        self.behind_guard(s, *s.mapped[-1])
        return True

    def behind_guard(self, s, kind, g, t, o, tag):
        """The place of a mapped guard, and sometimes a raw pointer to it"""
        p = Pointer(f'(*{g})', 'place', kind == 'RefMut', t, s, o, tag)
        p.owner, p.targets, p.short = g, [(o, t)], g
        self.pool.append(p)
        if self.rng.random() < 0.3:
            q = self.reach(p, o, t)
            x = self.fresh('p')
            self.put(f'let mut {x}: {q.rust_type()} = {strip(q.text)};')
            self.pool.append(Pointer(x, 'raw', q.mut, t, s, o, q.tag))

    def do_rc(self, s):
        """The functions of an `Rc` read all of the block, those of a `Weak` only the counters."""
        rng, t, r = self.rng, s.type, self.rng.random()
        name, a, w = t.name, rng.choice(s.strong or ['']), rng.choice(s.weak or [''])
        if 'counters of Rc' in OPEN and any('A' in b.states for b in s.borrows if b is not s.root):
            return False
        if w and (r < 0.5 or not a):
            r = rng.random()
            if r < 0.3:
                p = self.fresh('p')
                self.put(f'let mut {p}: *const {name} = {w}.as_ptr();')
                self.pool.append(Pointer(p, 'raw', False, t, s, 0))
            elif r < 0.5:
                self.put(f'h = m(h, {w}.strong_count() as u64);')
            elif r < 0.7 and s.strong:
                b = self.fresh('a')
                self.put(f'let mut {b}: Rc<{name}> = {w}.upgrade().unwrap();')
                s.strong.append(b)
            elif r < 0.85:
                p, b = self.fresh('p'), self.fresh('w')
                self.put(f'let mut {p}: *const {name} = Weak::into_raw({w});')
                self.pool.append(Pointer(p, 'raw', False, t, s, 0))
                self.put(f'let {b}: Weak<{name}> = Weak::from_raw({p});')
                s.weak[s.weak.index(w)] = b
            elif s.strong:
                self.put(f'drop({w});')
                s.weak.remove(w)
            else:
                self.put(f'h = m(h, {w}.upgrade().is_none() as u64);')
            return True
        if not a:
            return False
        if r < 0.55:
            b, how = self.fresh('a'), rng.random()
            if how < 0.6:
                self.put(f'let mut {b}: Rc<{name}> = {rng.choice([f"Rc::clone(&{a})", f"{a}.clone()"])};')
                s.strong.append(b)
            else:
                b = self.fresh('w')
                self.put(f'let {b}: Weak<{name}> = Rc::downgrade(&{a});')
                s.weak.append(b)
        elif r < 0.62:
            self.put(f'h = m(h, Rc::strong_count(&{a}) as u64 * 8 + Rc::weak_count(&{a}) as u64);')
        elif r < 0.72:
            if not valid(t, s.bytes) or limited(t, s.bytes):
                return False
            self.show(t, f'*{a}', copied(t, s.bytes))
        elif r < 0.8:
            p, b = self.fresh('p'), self.fresh('a')
            self.put(f'let mut {p}: *const {name} = Rc::into_raw({a});')
            if rng.random() < 0.4:
                self.put(f'Rc::increment_strong_count({p});')
                self.put(f'Rc::decrement_strong_count({p});')
                s.access(None, 0, s.size, False)
            self.put(f'let mut {b}: Rc<{name}> = Rc::from_raw({p});')
            s.strong[s.strong.index(a)] = b
            self.forget(a)
            self.pool.append(Pointer(p, 'raw', False, t, s, 0))
            return True
        elif r < 0.92 and valid(t, s.bytes) and not limited(t, s.bytes):
            if rng.random() < 0.3 and len(s.strong) == 1:
                self.show(t, rng.choice([f'Rc::try_unwrap({a}).ok().unwrap()', f'Rc::into_inner({a}).unwrap()']), copied(t, s.bytes))
                s.access(None, 0, s.size, False)
                s.strong.remove(a)
                self.forget(a)
                s.live = bool(s.weak)
                return True
            p, alone = self.fresh('p'), len(s.strong) == 1 and not s.weak
            unique = rng.choice([f'Rc::get_mut(&mut {a}).unwrap()'] * alone + [f'Rc::make_mut(&mut {a})'])
            self.put(f'let mut {p}: *mut {name} = &raw mut *{unique};')
            s.access(None, 0, s.size, False)
            if not alone:
                # The value goes to a block of its own.
                s.strong.remove(a)
                self.forget(a)
                s.live = bool(s.strong or s.weak)
                new = Storage(a, 'rc', s.size, s.align, list(s.bytes) if not s.strong else copied(t, s.bytes))
                new.type, new.strong, s = t, [a], new
                self.stores.append(s)
            self.pool.append(Pointer(p, 'raw', True, t, s, 0, s.borrow(None, 0, s.size, True)))
            return True
        else:
            self.put(f'drop({a});')
            s.strong.remove(a)
            self.forget(a)
            s.live = bool(s.strong or s.weak)
        s.access(None, 0, s.size, False)
        return True

    def do_refcell(self, s):
        rng, t, r, c = self.rng, s.type, self.rng.random(), s.name
        whole_ = valid(t, s.bytes) and not limited(t, s.bytes)
        if s.guard:
            kind, g = s.guard
            if r < (0.05 if self.theme == 'behind' else 0.2):
                self.put(f'drop({g});')
                self.forget(g)
                s.guard = None
            elif r < 0.3:
                self.put(f'h = m(h, {c}.try_borrow{rng.choice(["", "_mut"])}().is_err() as u64);')
            elif r < 0.6 and kind == 'RefMut':
                value, bs = self.value(t)
                self.put(f'*{g} = {value};')
                s.access(None, 0, s.size, True)
                s.bytes[:] = bs
            elif whole_:
                self.show(t, f'*{g}', copied(t, s.bytes))
                s.access(None, 0, s.size, False)
            else:
                return False
            return True
        if r < 0.6 or self.theme == 'behind':
            g, kind = self.fresh('g'), rng.choice(['Ref', 'RefMut', 'RefMut'])
            self.put(f'let mut {g}: {kind}<{t.name}> = {c}.borrow{"_mut" * (kind == "RefMut")}();')
            s.guard = kind, g
            for _ in range(2 if self.theme == 'behind' else rng.randrange(2)):
                self.new_behind()
            return True
        if r < 0.7:
            p = self.fresh('p')
            self.put(f'let mut {p}: *mut {t.name} = {c}.as_ptr();')
            self.pool.append(Pointer(p, 'raw', True, t, s, 0))
            return True
        value, bs = self.value(t)
        if r < 0.85 and whole_:
            self.show(t, f'{c}.replace({value})', copied(t, s.bytes))
        else:
            self.put(f'*{c}.{rng.choice(["get_mut", "borrow_mut"])}() = {value};')
        s.access(None, 0, s.size, True)
        s.bytes[:] = bs
        return True

    def do_empty(self):
        """Slices of values without bytes: every aligned address is right, also in a storage that has ended."""
        rng = self.rng
        z = rng.choice(EMPTY + [t for t in self.named if not t.size] * 3)
        p = rng.choice(self.pool or [None])
        if not p or p.kind != 'raw' or p.store.align % z.align:
            return False
        s = p.store
        o = rng.choice([p.offset] + [k for k in range(s.size + 1) if k % z.align == 0] * s.live) if p.type.kind != 'slice' else p.offset
        if o % z.align or p.type.kind == 'slice' and not s.live:
            return False
        name, n = self.name(z), rng.randrange(0, 6)
        q = self.reach(p, o, z, True) if s.live else Pointer(f'({p.text} as *mut {name})', 'raw', True, z, s, o, p.tag)
        value, i = self.value(z)[0], self.fresh('i')
        r, mut = rng.random(), rng.random() < 0.5
        if r < 0.5:
            x, tag = self.fresh('r'), None
            self.put(f'let {x}: &{"mut " * mut}[{name}] = std::slice::from_raw_parts{"_mut" * mut}({strip(q.text)}, {n});')
            self.put(rng.choice([f'h = m(h, {x}.len() as u64);', f'for {i} in {x}.iter() {{ h = m(h, 1); }}'] +
                                [f'h = m(h, (&raw const {x}[{n - 1}] as usize).wrapping_sub({x}.as_ptr() as usize) as u64);'] * (n > 0) +
                                [f'{x}[{n - 1}] = {value};', f'{x}.swap(0, {n - 1});'] * (mut and n > 0)))
            if s.live:
                self.pool.append(Pointer(x, 'ref', mut, slice_of(z, n), s, o, s.borrow(q.tag, o, 0, mut)))
        else:
            self.put(rng.choice([f'*{q.text} = {value};', f'{q.text}.write({value});', f'ptr::copy({strip(q.text)}, {q.text}.wrapping_add(2), {n});',
                                 f'ptr::copy_nonoverlapping({strip(q.text)}, {strip(q.text)}, {n});', f'ptr::swap({strip(q.text)}, {q.text}.add({n}));',
                                 f'for {i} in 0..{n} {{ let v: {name} = {q.text}.add({i}).read(); }}', f'{q.text}.write_bytes(255, {n});',
                                 f'h = m(h, ({q.text}.add({n}) == {q.text}) as u64);']))
        return True

    def do_overlap(self):
        """A copy within a storage from fields to others that overlap with them"""
        rng = self.rng
        pool = [p for p in self.pool if p.store.live and not p.store.readonly and p.store.size > 1]
        if not pool:
            return False
        p, u, n = rng.choice(pool), rng.choice([U8, U8, INTS['u16'], INTS['u32'], uninit(U8), *self.types]), rng.randrange(1, 6)
        s = p.store
        room = s.size - u.size * n
        if not u.size or room < 1 or s.align % u.align:
            return False
        i = rng.randrange(0, room // u.align + 1) * u.align
        j = i + rng.choice([-3, -2, -1, 1, 1, 2, 3]) * u.align
        q = rng.choice([q for q in pool if q.store is s])
        if not self.good('raw', p, u, i, n, True) or not self.good('w', q, u, j, n, True) or abs(i - j) >= u.size * n:
            return False
        a, b = self.reach(p, i, u), self.reach(q, j, u, True)
        self.put(rng.choice([f'ptr::copy({strip(a.text)}, {strip(b.text)}, {n});', f'{a.text}.copy_to({strip(b.text)}, {n});']))
        self.written(b, self.read(a, n))
        return True

    def do_number(self):
        """The address of a pointer is kept, and becomes a pointer again whenever that is used."""
        rng = self.rng
        pool = [p for p in self.pool if p.store.live and p.type.kind != 'slice' and p.tag is not ANY and p.kind != 'place']
        if not pool:
            return False
        p, n = rng.choice(pool), self.fresh('n')
        q = p if p.kind == 'raw' and rng.random() < 0.5 else Pointer(p.raw(), 'raw', p.mut, p.type, p.store, p.offset, p.tag)
        self.put(f'let {n}: usize = {strip(q.text)} as usize;')
        p.store.expose(p.tag)
        t, w = self.name(p.type), p.word()
        text = rng.choice([f'({n} as *{w} {t})'] * 3 + [f'ptr::with_exposed_provenance{"_mut" * p.mut}::<{t}>({n})'])
        self.pool.append(Pointer(text, 'raw', p.mut, p.type, p.store, p.offset, ANY))
        return True

    def do_match(self):
        """A reference to a field of an enum, from a pattern; then the enum may get another variant, and the reference is
        used if it still can be."""
        rng = self.rng
        enums = [t for t in self.types if t.kind == 'enum' and t.size and any(v[1] for v in t.variants)]
        q = self.find('ref', enums, quiet=True, mut=rng.random() < 0.5) if enums else None
        if not q or not q.store.live:
            return False
        t, s, o = q.type, q.store, q.offset
        n, ts, os_, _ = variant_of(t, s.bytes[o:o + t.size])
        ks = [k for k, u in enumerate(ts) if u.kind != 'enum' or rng.random() < 0.3]
        if not ks:
            return False
        mut = q.mut and not s.readonly and s.access(q.tag, o, t.size, True, True) and rng.random() < 0.5
        k, r, x = rng.choice(ks), self.fresh('r'), self.fresh('x')
        u, at = ts[k], o + os_[k]
        self.name(u)
        pattern = Types.variant(t, n, [x if i == k else '_' for i in range(len(ts))])
        other = ', _ => panic!()' if len(t.variants) > 1 or t.empty else ''
        self.put(f'let {r}: &{"mut " * mut}{u.name} = match &{"mut " * mut}*{q.text} {{ {pattern} => {x}{other} }};')
        tag = s.borrow(s.borrow(q.tag, o, t.size, mut), at, u.size, mut)
        self.pool.append(Pointer(r, 'ref', mut, u, s, at, tag))
        if rng.random() < 0.7 and not s.readonly and s.access(q.tag, o, t.size, True, True):
            others = [v for v in t.variants if v[0] != n and v[3]]
            if others and rng.random() < 0.7:
                # Only the bytes that tell the variant
                i, b = rng.choice(list(rng.choice(others)[3].items()))
                self.put(f'*({strip(q.text)} as *mut {t.name} as *mut u8).add({i}) = {b};')
                s.access(q.tag, o + i, 1, True)
                s.bytes[o + i] = b
            else:
                value, bs = self.value(t)
                self.put(f'*({strip(q.text)} as *mut {t.name}) = {value};')
                s.access(q.tag, o, t.size, True)
                s.bytes[o:o + t.size] = bs
            bs = s.bytes[at:at + u.size]
            if s.access(tag, at, u.size, False, True) and valid(u, bs) and not limited(u, bs):
                self.show(u, f'*{r}', copied(u, bs))
                s.access(tag, at, u.size, False)
        return True

    def do_cycle(self):
        """A value that has a `Weak` to itself"""
        rng = self.rng
        if self.depth:
            return False
        n, a, b, w, p, q, o = rng.randrange(1, 100), *(self.fresh(x) for x in 'abwppo')
        node = 'pub struct Node { v: u32, me: RefCell<Weak<Node>>, out: *mut u64 }'
        drop_ = rng.choice(['', 'impl Drop for Node { fn drop(&mut self) { unsafe { *self.out += '
                            '1 + self.me.borrow().strong_count() as u64 * 4 + self.me.borrow().upgrade().is_none() as u64; } } }'])
        for i in [i for i in self.declared if ' Node ' in i]:
            drop_ = i.partition(chr(10))[2]
        text = node + chr(10) + drop_
        if text not in self.declared:
            self.declared.append(text)
        self.put(f'let mut {o}: u64 = 0;')
        self.put(f'let {q}: *mut u64 = &raw mut {o};')
        self.put(f'let {a}: Rc<Node> = Rc::new(Node {{ v: {n}, me: RefCell::new(Weak::new()), out: {q} }});')
        self.put(f'*{a}.me.borrow_mut() = Rc::downgrade(&{a});')
        self.put(f'let {p}: *const u32 = &raw const (*Rc::as_ptr(&{a})).v;')
        outside = rng.random() < 0.6
        if outside:
            self.put(f'let {w}: Weak<Node> = {rng.choice([f"Rc::downgrade(&{a})", f"{a}.me.borrow().clone()", f"Weak::clone(&*{a}.me.borrow())"])};')
        r = rng.random()
        if r < 0.3:
            self.put(f'let {b}: Rc<Node> = {a}.me.borrow().upgrade().unwrap();')
            self.put(f'h = m(h, Rc::ptr_eq(&{a}, &{b}) as u64 + Rc::strong_count(&{b}) as u64 * 2 + Rc::weak_count(&{b}) as u64 * 16);')
            self.put(f'drop({b});')
        elif r < 0.5:
            self.put(f'*{a}.me.borrow_mut() = Weak::new();')
        end = rng.choice(['drop', 'drop', 'unwrap', 'leak'])
        if end == 'drop':
            self.put(f'drop({a});')
        elif end == 'unwrap':
            self.put(f'let {b}: Node = Rc::try_unwrap({a}).ok().unwrap();')
            self.put(f'h = m(h, {b}.v as u64 + {b}.me.borrow().upgrade().is_none() as u64);')
            self.put(f'drop({b});' if rng.random() < 0.5 else f'mem::forget({b});')
        else:
            self.put(f'mem::forget({a});')
        if outside:
            self.put(f'h = m(h, {w}.strong_count() as u64 * 2 + {w}.upgrade().is_none() as u64);')
        if outside or end == 'leak':
            self.put(f'h = m(h, *{p} as u64);')
        if outside:
            self.put(f'drop({w});')
        if self.armed and end != 'leak':
            self.put(f'h = m(h, *{p} as u64);')
            self.done = True
        self.put(f'h = m(h, *{q});')
        return True

    def twin(self, size, align, many=False):
        """Another type with this size, or, for `many`, one of which some have this size together."""
        ts = [t for t in [*self.types, *INTS.values()] if t.size and t.align == align and not t.cells() and
              (t.size == size or many and size % t.size == 0)]
        return self.rng.choice(ts) if ts else None

    def do_retype(self):
        """An owner is taken apart, and put together again for values of another type."""
        rng = self.rng
        if self.depth:
            return False
        pool = [s for s in self.stores if s.live and s.size and (s.kind == 'vec' and s.level == 0 or s.kind == 'rc' and len(s.strong) == 1 and not s.weak)]
        if not pool or rng.random() < 0.3:
            # A vector of any elements, which is not dropped.
            q = self.find('at', quiet=True, mut=True, where=lambda p: not p.store.readonly)
            if not q or not q.type.size or not q.store.live or q.type.cells() or q.type.kind == 'slice':
                return False
            t, v, s = q.type, self.fresh('w'), q.store
            n = rng.randrange(1, (s.size - q.offset) // t.size + 1)
            self.put(f'let mut {v}: ManuallyDrop<Vec<{self.name(t)}>> = ManuallyDrop::new(Vec::from_raw_parts({strip(q.text)}, {n}, {n}));')
            for _ in range(rng.randrange(1, 3)):
                i = rng.randrange(n)
                p = Pointer(f'{v}[{i}]', 'place', True, t, s, q.offset + i * t.size, q.tag)
                p.targets = [(q.offset, slice_of(t, n))]
                self.pool.append(p)
            return True
        counted = [s for s in pool if s.kind == 'rc']
        s = rng.choice(counted if counted and rng.random() < 0.6 else pool)
        old, t = self.name(s.type), self.twin(s.size, s.align, s.kind == 'vec')
        if not t:
            return False
        name = self.name(t)
        if s.kind == 'vec':
            v, o, room = self.fresh('w'), self.fresh('o'), s.size // t.size
            n = min(room, s.length * s.type.size // t.size)
            n = n if rng.random() < 0.7 else rng.randrange(n + 1)
            self.put(f'let mut {v}: Vec<{name}> = {{ let mut {o}: ManuallyDrop<Vec<{old}>> = ManuallyDrop::new({s.name}); '
                     f'Vec::from_raw_parts({o}.as_mut_ptr() as *mut {name}, {n}, {room}) }};')
            self.forget(s.name)
            s.name, s.type, s.length = v, t, n
        else:
            a, b = s.strong[0], self.fresh('a')
            s.access(None, 0, s.size, False)
            if rng.random() < 0.4:
                c, (value, bs) = self.fresh('a'), self.value(t)
                self.put(f'let {c}: Rc<Cell<{name}>> = Rc::from_raw(Rc::into_raw({a}) as *const Cell<{name}>);')
                self.put(rng.choice([f'{c}.set({value});', f'*{c}.as_ptr() = {value};']))
                s.access(None, 0, s.size, True)
                s.bytes[:] = bs
                self.put(f'let mut {b}: Rc<{old}> = Rc::from_raw(Rc::into_raw({c}) as *const {old});')
            else:
                self.put(f'let mut {b}: Rc<{name}> = Rc::from_raw(Rc::into_raw({a}) as *const {name});')
                s.type = t
            self.forget(a)
            s.strong = [b]
        self.new_behind()
        return True

    def do_vector(self):
        """The methods of a vector that move its elements"""
        rng = self.rng
        pool = [s for s in self.stores if s.live and s.kind == 'vec' and s.level == self.depth and s.type.size]
        if not pool:
            return False
        s = rng.choice(pool)
        t, v, n = s.type, s.name, s.length
        size, r = t.size, rng.random()
        self.name(t)
        i = rng.randrange(n + 1)
        here = s.bytes[i * size:(i + 1) * size]
        if r < 0.35 and (n + 1) * size <= s.size:
            i = n if rng.random() < 0.4 else i
            value, bs = self.value(t)
            self.put(f'{v}.push({value});' if i == n else f'{v}.insert({i}, {value});')
            s.access(None, i * size, (n - i) * size, False)
            s.access(None, i * size, (n + 1 - i) * size, True)
            s.bytes[i * size:(n + 1) * size] = bs + s.bytes[i * size:n * size]
            s.length += 1
        elif r < 0.65 and i < n and valid(t, here) and not limited(t, here):
            how = rng.choice(['remove', 'remove', 'swap_remove'])
            last = s.bytes[(n - 1) * size:n * size]
            self.show(t, f'{v}.{how}({i})', copied(t, here))
            s.access(None, i * size, (n - i) * size, False)
            if i < n - 1:
                s.access(None, i * size, (n - 1 - i) * size if how == 'remove' else size, True)
            if how == 'remove':
                s.bytes[i * size:(n - 1) * size] = s.bytes[(i + 1) * size:n * size]
            else:
                s.bytes[i * size:(i + 1) * size] = last
            s.length -= 1
        elif r < 0.7:
            self.put(rng.choice([f'{v}.truncate({i});', f'{v}.set_len({i});']))
            s.length = i
        elif r < 0.8 and not self.depth:
            more, p = s.size // size - n + rng.randrange(0, 3), self.fresh('p')
            room = max(n + more, s.size // size * 2, 8 if size == 1 else 4)
            if room * size > 160:
                return False
            self.put(f'{v}.reserve({more});')
            if (n + more) * size > s.size:
                s.live = False
                self.forget(v)
                s, old = Storage(v, 'vec', room * size, s.align, s.bytes + [None] * (room * size - s.size)), s
                s.type, s.length, s.level = t, n, old.level
            self.put(f'let mut {p}: *mut {t.name} = {v}.as_mut_ptr();')
            self.add(Pointer(p, 'raw', True, t, s, 0))
        else:
            self.put(f'h = m(h, {v}.len() as u64 * 16 + {v}.capacity() as u64);')
        return True

    def do_elements(self):
        """The methods of a vector that move many of its elements"""
        rng = self.rng
        pool = [s for s in self.stores if s.live and s.kind == 'vec' and s.level == self.depth and s.type.size]
        if not pool:
            return False
        s = rng.choice(pool)
        t, v, n = s.type, s.name, s.length
        size, name = t.size, self.name(t)
        i, k = sorted(rng.choices(range(n + 1), k=2))
        values = [s.bytes[x * size:(x + 1) * size] for x in range(n)]
        fine = all(valid(t, x) and not limited(t, x) for x in values)
        simple = t.kind in ('int', 'bool', 'char') and size < 16
        how = rng.choice(['drain', 'drain', 'drain', 'split_off', 'split_off', 'retain', 'retain', 'resize_with', 'extend', 'extend', 'into_iter', 'clear'])
        if how == 'drain':
            range_ = rng.choice([f'{i}..{k}'] * 2 + [f'{i}..'] * (k == n) + [f'..{k}'] * (i == 0))
            s.access(None, i * size, (k - i) * size, False)
            if rng.random() < 0.15:
                self.put(f'mem::forget({v}.drain({range_}));')
                s.length = i
                return True
            if fine and simple and rng.random() < 0.6:
                x = self.fresh('x')
                self.put(f'for {x} in {v}.drain({range_}) {{ h = m(h, {x} as u64); }}')
            elif fine and k > i and rng.random() < 0.6:
                last = rng.random() < 0.5
                self.show(t, f'{v}.drain({range_}).{"next_back" if last else "next"}().unwrap()', copied(t, values[k - 1 if last else i]))
            elif fine or 'drained values' not in OPEN:
                self.put(f'drop({v}.drain({range_}));')
            else:
                return False
            if k > i and k < n:
                s.access(None, k * size, (n - k) * size, False)
                s.access(None, i * size, (n - k) * size, True)
                s.bytes[i * size:(i + n - k) * size] = s.bytes[k * size:n * size]
            s.length = n - (k - i)
        elif how == 'split_off' and i < n and not self.depth:
            w, p = self.fresh('w'), self.fresh('p')
            self.put(f'let mut {w}: Vec<{name}> = {v}.split_off({i});')
            self.put(f'let mut {p}: *mut {name} = {w}.as_mut_ptr();')
            s.access(None, i * size, (n - i) * size, False)
            new = Storage(w, 'vec', (n - i) * size, s.align, s.bytes[i * size:n * size])
            new.type, new.length, new.level = t, n - i, self.depth
            s.length = i
            self.add(Pointer(p, 'raw', True, t, new, 0))
        elif how == 'retain' and fine and n:
            keep, c, x = [rng.random() < 0.6 for _ in range(n)], self.fresh('c'), self.fresh('x')
            bits = sum(1 << i for i, b in enumerate(keep) if b)
            self.put(f'let mut {c}: u32 = 0;')
            mut = rng.random() < 0.4
            self.put(f'{v}.retain{"_mut" * mut}(|{x}: &{"mut " * mut}{name}| {{ {c} += 1; {bits} >> ({c} - 1) & 1 == 1 }});')
            s.access(None, 0, n * size, False)
            to = 0
            for i, b in enumerate(keep):
                if b and to < i:
                    s.access(None, to * size, size, True)
                    s.bytes[to * size:(to + 1) * size] = s.bytes[i * size:(i + 1) * size]
                to += b
            s.length = to
        elif how == 'resize_with':
            m = rng.randrange(s.size // size + 1)
            value, bs = self.value(t)
            self.put(f'{v}.resize_with({m}, || {value});')
            for i in range(n, m):
                s.access(None, i * size, size, True)
                s.bytes[i * size:(i + 1) * size] = bs
            s.length = m
        elif how == 'extend':
            q = self.find('r', [t], rng.randrange(1, 3), quiet=True, where=lambda p: p.store is not s)
            m = 1 if not q else next(m for m in (2, 1) if m == 1 or q.fits(q.offset, 2 * size, 1) and self.good('r', q, t, q.offset, 2, False))
            if not q or (n + m) * size > s.size or any(limited(t, q.store.bytes[q.offset + x * size:q.offset + (x + 1) * size]) for x in range(m)):
                return False
            self.put(f'{v}.extend_from_slice(&*ptr::slice_from_raw_parts({strip(q.text)}, {m}));')
            bs = self.read(q, m)
            s.access(None, n * size, m * size, True)
            s.bytes[n * size:(n + m) * size] = bs
            s.length = n + m
        elif how == 'into_iter' and fine and not self.depth:
            x = self.fresh('x')
            if simple and rng.random() < 0.6:
                self.put(f'for {x} in {v} {{ h = m(h, {x} as u64); }}')
            else:
                self.put(f'{{ let mut {x}: std::vec::IntoIter<{name}> = {v}.into_iter(); h = m(h, {x}.{rng.choice(["next", "next_back"])}().is_some() as u64); }}')
            s.live = False
            self.forget(v)
        elif how == 'clear':
            self.put(f'{v}.clear();')
            s.length = 0
        else:
            return False
        return True

    def do_arrays(self):
        """Arrays made from arrays, arrays of references, and elements that are found by a closure"""
        rng = self.rng
        some = [t for t in self.types if t.kind == 'array' and t.size and not t.cells()] + [array(rng.choice([U8, BOOL, INTS['u16'], INTS['u32']]), rng.randrange(2, 5))]
        q = self.find('ref', some, quiet=True)
        if not q or not q.store.live or not q.type.size:
            return False
        a, s, o = q.type, q.store, q.offset
        t, n, x, v = a.to, len(a.parts), self.fresh('x'), self.fresh('v')
        size, name, i = t.size, self.name(t), rng.randrange(n)
        mut = q.mut and s.access(q.tag, o, a.size, True, True) and rng.random() < 0.7
        word, letters = ('mut', 'mut ') if mut else ('const', '')
        how, values = rng.choice(['map', 'map', 'from_fn', 'each', 'each', 'each', 'find', 'find', 'find_map', 'find_map']), [self.bytes_at(q)[k * size:(k + 1) * size] for k in range(n)]
        if how in ('map', 'from_fn'):
            if any(limited(t, bs) for bs in values):
                return False
            self.read(q)
            if how == 'map' and t.kind in ('int', 'bool', 'char'):
                self.put(f'let {v}: [u64; {n}] = {rng.choice([f"{strip(q.text)}.read()" if q.text.isalnum() else f"(*{q.text})", f"(*{q.text})"])}.map(|{x}: {name}| {x} as u64 * 3);')
                self.put(f'h = m(h, {" ^ ".join(f"{v}[{k}]" for k in range(n))});')
            elif how == 'map':
                self.put(f'let {v}: [({name}, u8); {n}] = (*{q.text}).map(|{x}: {name}| ({x}, 7));')
                self.put(f'h = m(h, {self.fold(t, f"{v}[{i}].0", values[i])});')
            else:
                back = rng.random() < 0.5
                self.put(f'let {v}: [{name}; {n}] = std::array::from_fn(|{x}: usize| *({q.text} as *const {name}).add({f"{n - 1} - {x}" if back else x}));')
                self.put(f'h = m(h, {self.fold(t, f"{v}[{i}]", values[n - 1 - i if back else i])});')
            return True
        tag = s.borrow(q.tag, o, a.size, mut, shared(a))
        whole_ = f'(&{letters}*{q.text})'
        if how == 'each':
            self.put(f'let {letters}{v}: [&{letters}{name}; {n}] = {whole_}.each_{"mut" if mut else "ref"}();')
            for k in rng.sample(range(n), min(n, 2)):
                self.pool.append(Pointer(f'{v}[{k}]', 'ref', mut, t, s, o + k * size, s.borrow(tag, o + k * size, size, mut, shared(t))))
            return True
        c, p = self.fresh('c'), self.fresh('p')
        list_ = whole_ if rng.random() < 0.6 else f'(&{letters}*ptr::slice_from_raw_parts{"_mut" * mut}({q.text} as *{word} {name}, {n}))'
        parts = [y for y in t.paths() if not y[3] and y[2].size and '[' not in y[0]]
        path, d, u = rng.choice(parts)[:3] if parts and how == 'find_map' and rng.random() < 0.6 else ('', 0, t)
        self.put(f'let mut {c}: u32 = 0;')
        if how == 'find':
            made = f'{list_}.iter{"_mut" * mut}().find(|{x}: &&{letters}{name}| {{ {c} += 1; {c} > {i} }}).unwrap()'
        else:
            made = f'{list_}.iter{"_mut" * mut}().find_map(|{x}: &{letters}{name}| {{ {c} += 1; if {c} > {i} {{ Some(&raw {word} {f"{x}{path}" if path else f"*{x}"}) }} else {{ None }} }}).unwrap()'
        self.put(f'let {p}: *{word} {self.name(u)} = {made};')
        self.put(f'h = m(h, {c} as u64);')
        self.pool.append(Pointer(p, 'raw', mut, u, s, o + i * size + d, s.borrow(tag, o + i * size, size, mut, shared(t))))
        return True

    def do_question(self):
        """References that go through functions with `?`"""
        rng = self.rng
        q = self.find('ref', quiet=True)
        if not q or not q.store.live or not q.type.size:
            return False
        t, s, o, text = q.type, q.store, q.offset, strip(q.text)
        name, bs, mut = self.name(t), self.bytes_at(q), q.mut and s.access(q.tag, o, t.size, True, True)
        plain, x, how = not t.cells() and not limited(t, bs), self.fresh('r'), rng.random()
        if how < 0.15:
            self.put(rng.choice([f'h = m(h, try_ref({text}, {rng.randrange(10, 99)}).err().unwrap() as u64);', f'h = m(h, try_mut(ptr::null_mut::<{name}>()).is_none() as u64);']))
            s.borrow(q.tag, o, t.size, False, shared(t))
        elif how < 0.35 and plain:
            self.show(t, f'try_read({text}, {rng.randrange(1, 100)}).unwrap()', bs)
            s.borrow(q.tag, o, t.size, False)
        elif how < 0.5 and mut and plain:
            value, bs = self.value(t)
            if not s.live or not s.access(q.tag, o, t.size, True, True):
                return False
            self.put(f'*try_mut({text}).unwrap() = {value};')
            s.access(s.borrow(q.tag, o, t.size, True), o, t.size, True)
            s.bytes[o:o + t.size] = bs
        elif how < 0.65 and mut:
            q2 = self.find('ref', quiet=True, mut=True, where=lambda p: p.mut and not p.store.readonly)
            if not q2 or not q2.type.size:
                return False
            y, first = self.fresh('r'), s.borrow(q.tag, o, t.size, True, shared(t))
            self.put(f'let ({x}, {y}): (&mut {name}, &mut {self.name(q2.type)}) = try_both({text}, {strip(q2.text)}).unwrap();')
            self.pool += [Pointer(x, 'ref', True, t, s, o, first),
                          Pointer(y, 'ref', True, q2.type, q2.store, q2.offset, q2.store.borrow(q2.tag, q2.offset, q2.type.size, True, shared(q2.type)))]
        else:
            self.put(f'let {x}: &mut {name} = try_mut({text}).unwrap();' if mut else f'let {x}: &{name} = try_ref({text}, {rng.randrange(9)}).unwrap();')
            self.pool.append(Pointer(x, 'ref', mut, t, s, o, s.borrow(q.tag, o, t.size, mut, shared(t))))
        return True

    def do_moved(self):
        """Parts of a variable or a box are moved out, and other values are written there. What is there at the end is
        dropped only if the variable has it, not if a pointer wrote it."""
        rng = self.rng
        if self.depth:
            return False
        k, w, o, x, p, y = (self.fresh(c) for c in 'KWoxpy')
        t, u = rng.choice([U8, INTS['u16'], INTS['u32'], INTS['u64'], BOOL]), rng.choice([U8, INTS['u16'], INTS['u64'], CHAR])
        inner = [f'a: {t.name}', "out: &'static Cell<u64>"]
        outer, box, own, kind = [f'd: {k}', f'e: {k}', f'n: {u.name}'], rng.random() < 0.4, rng.random() < 0.2, rng.random()
        rng.shuffle(inner), rng.shuffle(outer)
        if kind < 0.2:
            outer = [y.replace('d: ', '0: ').replace('e: ', '1: ').replace('n: ', '2: ') for y in outer]
        self.declared.append(f'pub struct {k} {{ {", ".join(inner)} }}\nimpl Drop for {k} {{ fn drop(&mut self) {{ self.out.set(self.out.get().wrapping_mul(31).wrapping_add(1 + self.a as u64)); }} }}\n'
                             f'{rng.choice(["", "", "#[repr(C)] "])}pub struct {w} {{ {", ".join(outer)} }}'.replace('0: ', 'd: ').replace('1: ', 'e: ').replace('2: ', 'n: '))
        one = lambda: f'{k} {{ a: {self.value(t)[0]}, out: &*(&raw const {o}) }}'
        both = lambda: f'{w} {{ d: {one()}, e: {one()}, n: {self.value(u)[0]} }}'
        at = f'(*{x})' if box else x
        lines, self.lines = self.lines, []
        self.put(f'let mut {x}: {f"Box<{w}>" if box else w} = {f"Box::new({both()})" if box else both()};')
        self.put(f'let mut {p}: *mut {w} = ' + rng.choice([f'&raw mut {at}'] * 4 + [f'&mut {at}', f'ptr::addr_of_mut!({at})']) + ';')
        if own:
            self.put(f'let mut {y}: ManuallyDrop<{w}> = ManuallyDrop::new({both()});')
        has, there, gone = dict.fromkeys('den', 'yes'), dict.fromkeys('den', True), False
        for _ in range(rng.randrange(3, 11)):
            f, r, z = rng.choice('dde'), rng.random(), self.fresh('y')
            place = rng.choice([f'(*{p})'] * 3 + [at] * (has[f] == 'yes' and not gone))
            if r < 0.3 and has[f] == 'yes' and not gone:
                away = f'{x}.{f}'
                takes = [f'let {z} = move || {{ let r: &{k} = &{away}; r.a as u64 }}; h = m(h, {z}());'] * (not box)
                move = rng.choice(takes + [f'drop({away});', f'let {z}: {k} = {away};', f'mem::forget({away});', f'{{ let {z}: {k} = {away}; }}', f'let {z}: Box<{k}> = Box::new({away});',
                                   f'let {z}: ManuallyDrop<{k}> = ManuallyDrop::new({away});',
                                   f'drop(Some({away}));', f'let {z}: [{k}; 1] = [{away}];', f'match {away} {{ {z} => {{ h = m(h, {z}.a as u64); }} }}'])
                has[f] = 'no'
                if rng.random() < 0.25:
                    move, has[f] = f'if h % 2 == {rng.randrange(2)} {{ {move} }}', 'maybe'
                self.put(move)
                there[f] = False
            elif r < 0.36 and set(has.values()) == {'yes'} and not gone:
                self.put(rng.choice([f'drop({at});', f'let {z}: {w} = {at};', f'{{ let {z}: {w} = {at}; }}', f'mem::forget({at});', f'let {z}: Box<{w}> = Box::new({at});',
                                     f'let {z}: ManuallyDrop<{w}> = ManuallyDrop::new({at});', f'drop([{at}]);']))
                has, there, gone = dict.fromkeys('den', 'no'), dict.fromkeys('den', False), True
            elif r < 0.55:
                self.put(rng.choice([f'ptr::write(&raw mut (*{p}).{f}, {one()});', f'(&raw mut (*{p}).{f}).write({one()});',
                                     f'({p}.byte_add(mem::offset_of!({w}, {f})) as *mut {k}).write({one()});']))
                there[f] = True
            elif r < 0.62:
                copies = own and (box or set(has.values()) == {'yes'} or 'bytes into moved variables' not in OPEN)
                self.put(rng.choice([f'ptr::write({p}, {both()});', f'{p}.write({both()});'] + [
                    f'ptr::copy_nonoverlapping(&raw const *{y}, {p}, 1);', f'ptr::copy(&raw const *{y}, {p}, 1);', f'ptr::swap({p}, &raw mut *{y});',
                    f'ptr::copy(&raw const *{y} as *const u8, {p} as *mut u8, mem::size_of::<{w}>());'] * 2 * copies))
                there = dict.fromkeys('den', True)
            elif r < 0.7:
                self.put(f'(*{p}).n = {self.value(u)[0]};')
                there['n'] = True
            elif r < 0.78 and there[f]:
                self.put(f'(*{p}).{f}.a = {self.value(t)[0]};')
            elif r < 0.82 and there[f] and has[f] != 'yes':
                self.put(rng.choice([f'ptr::drop_in_place(&raw mut (*{p}).{f});', f'drop(ptr::read(&raw const (*{p}).{f}));']))
            elif r < 0.9 and not gone:
                self.put(f'{x}.{f} = {one()};')
                has[f], there[f] = 'yes', True
            elif r < 0.9:
                self.put(f'{at} = {both()};')
                has, there, gone = dict.fromkeys('den', 'yes'), dict.fromkeys('den', True), False
            elif all(there[g] for g in 'de'):
                self.put(f'mem::swap(&mut (*{p}).d, &mut (*{p}).e);')
            if there[f] and rng.random() < 0.6:
                self.put(f'h = m(h, {place}.{f}.a as u64);')
            if there['n'] and rng.random() < 0.3:
                self.put(f'h = m(h, (*{p}).n as u64);')
        if self.armed and rng.random() < 0.3 and (box or set(has.values()) == {'yes'} or 'bytes into moved variables' not in OPEN):
            self.put(f'ptr::write(({p} as *mut u8).add({rng.choice([0, 200, 300])}), 77);')
            self.done = True
        inside, self.lines = '\n            '.join(self.lines), lines
        self.put(f'let mut {o}: Cell<u64> = Cell::new(0);')
        self.put(f'{{\n            {inside}\n        }}')
        self.put(f'h = m(h, {o}.get());')
        return True

    def do_cells(self):
        """Values that are seen as cells"""
        rng = self.rng
        q = self.find('ref', [U8, BOOL, INTS['u16'], INTS['u32'], INTS['i32'], INTS['u64'], *[t for t in self.types if t.kind in ('tuple', 'array', 'struct')
                                                                                              and t.size and not t.cells()]],
                      quiet=True, mut=True, where=lambda p: not p.store.readonly)
        if not q or not q.store.live or q.type.cells():
            return False
        t, s, o, x = q.type, q.store, q.offset, self.fresh('r')
        cell, n = uninit(t, 'Cell', 'cell'), 0
        while o + (n + 1) * t.size <= s.size and valid(t, s.bytes[o + n * t.size:o + (n + 1) * t.size]):
            n += 1
        n = rng.randrange(1, n + 1)
        if not s.access(q.tag, o, n * t.size, True, True):
            return False
        name = self.name(cell)
        if rng.random() < 0.35:
            tag = s.borrow(s.borrow(q.tag, o, t.size, True), o, t.size, False, set(range(t.size)))
            self.put(f'let {x}: &{name} = Cell::from_mut(&mut *{q.text});')
            self.pool.append(Pointer(x, 'ref', False, cell, s, o, tag))
            return True
        mut = rng.random() < 0.3
        tag = s.borrow(q.tag, o, n * t.size, mut, set(range(n * t.size)))
        self.put(f'let {x}: &{"mut " * mut}[{name}] = ' + rng.choice([
            f'std::slice::from_raw_parts{"_mut" * mut}({q.text} as *{"mut" if mut else "const"} {name}, {n});',
            f'&{"mut " * mut}*({q.text} as *{"mut" if mut else "const"} [{name}; {n}]);']))
        self.pool.append(Pointer(x, 'ref', mut, slice_of(cell, n), s, o, tag))
        i, j = rng.randrange(n), rng.randrange(n)
        if rng.random() < 0.6:
            self.put(rng.choice([f'{x}[{i}].swap(&{x}[{j}]);', f'Cell::swap(&{x}[{i}], &{x}[{j}]);']))
            a, b = (s.bytes[o + k * t.size:o + (k + 1) * t.size] for k in (i, j))
            for k, bs in ((i, b), (j, a)) if i != j else ():
                s.access(tag, o + k * t.size, t.size, True)
                s.bytes[o + k * t.size:o + (k + 1) * t.size] = bs
        return True

    def do_drops(self):
        """Values with a `Drop` that came to their place as bytes, and end in many ways; their order is written down."""
        rng = self.rng
        if self.depth:
            return False
        k, o, a, b, p = (self.fresh(x) for x in 'KOabp')
        fields = [(chr(97 + i), rng.choice([U8, INTS['u16'], INTS['u32'], INTS['u64'], BOOL, BOOL, CHAR])) for i in range(rng.randrange(1, 4))]
        out, cell, make = rng.choice([('*const Cell<u64>', '(*self.out)', f'&raw const {o}'), ("&'static Cell<u64>", 'self.out', f'&*(&raw const {o})'),
                                      ('NonNull<Cell<u64>>', '(*self.out.as_ptr())', f'NonNull::new_unchecked(&raw mut {o})')])
        parts = [f'{x}: {t.name}' for x, t in fields] + [f'out: {out}']
        rng.shuffle(parts)
        said = ' ^ '.join(f'self.{x} as u64' for x, _ in fields)
        self.declared.append(f'{rng.choice(["", "", "#[repr(C)] "])}pub struct {k} {{ {", ".join(parts)} }}\nimpl Drop for {k} {{ fn drop(&mut self) {{ unsafe {{ '
                             f'{cell}.set({cell}.get().wrapping_mul(31).wrapping_add(1 + ({said}))); }} }} }}')
        one = lambda: f'{k} {{ {", ".join(f"{x}: {self.value(t)[0]}" for x, t in fields)}, out: {make} }}'
        t, new, at, taken = rng.choice([
            (k, lambda: one(), '', ''), (k, lambda: one(), '', ''),
            (f'Option<{k}>', lambda: rng.choice([f'Some({one()})'] * 4 + ['None']), None, ''),
            (f'Result<{k}, u8>', lambda: rng.choice([f'Ok({one()})'] * 4 + ['Err(3)']), None, ''),
            (f'[{k}; 2]', lambda: f'[{one()}, {one()}]', '[1]', '[x, _]'), (f'(u8, {k})', lambda: f'(2, {one()})', '.1', '(_, x)'),
            (f'({k}, {k})', lambda: f'({one()}, {one()})', '.0', '(_, x)'), (f'[Option<{k}>; 2]', lambda: f'[None, Some({one()})]', None, '[_, x]')])
        self.put(f'let mut {o}: Cell<u64> = Cell::new(0);')
        self.put(f'let mut {a}: ManuallyDrop<{t}> = ManuallyDrop::new({new()});')
        self.put(f'let mut {b}: MaybeUninit<{t}> = MaybeUninit::uninit();')
        self.put(f'let {p}: *mut {t} = {b}.as_mut_ptr();')
        i, y = self.fresh('i'), self.fresh('y')
        self.put(rng.choice([
            f'ptr::copy_nonoverlapping(&raw const {a} as *const u8, {p} as *mut u8, mem::size_of::<{t}>());',
            f'ptr::copy(&raw const {a} as *const {t}, {p}, 1);', f'{p}.write(ManuallyDrop::take(&mut {a}));',
            f'for {i} in 0..mem::size_of::<{t}>() {{ *({p} as *mut MaybeUninit<u8>).add({i}) = *(&raw const {a} as *const MaybeUninit<u8>).add({i}); }}',
            f'ptr::swap_nonoverlapping(&raw mut {a} as *mut MaybeUninit<{t}>, &raw mut {b}, 1); ptr::copy_nonoverlapping({p}, &raw mut {a} as *mut {t}, 1);']))
        x, u = rng.choice(fields)
        for _ in range(rng.randrange(1, 5)):
            if rng.random() < 0.3:
                value = self.value(u)[0]
                self.put(f'(*{p}){at}.{x} = {value};' if at is not None else f'if let Some({y}) = &mut *{p} {{ {y}.{x} = {value}; }}'
                         if t[0] == 'O' else f'*{p} = {new()};')
            self.put(rng.choice([
                f'drop({p}.read());', f'{b}.assume_init_drop();', f'ptr::drop_in_place({p});', f'*{p} = {new()};', f'{p}.write({new()});',
                f'let {y}: {t} = {p}.read();', f'{{ let {y}: {t} = {p}.read(); h = m(h, 3); }}', f'let _ = {p}.read();', f'mem::forget({p}.read());',
                f'drop(Box::new({p}.read()));', f'drop(vec![{p}.read(), {new()}]);', f'drop(Rc::new({p}.read()));',
                f'drop(mem::replace(&mut *{p}, {new()}));', f'mem::swap(&mut *{p}, &mut *{a});', f'ManuallyDrop::drop(&mut {a});',
                f'ptr::drop_in_place(ptr::slice_from_raw_parts_mut({p}, 1));', f'{{ let mut {y}: {t} = {p}.read(); {y} = {new()}; }}',
                f'{{ let mut {y}: Vec<{t}> = Vec::with_capacity(3); ptr::copy_nonoverlapping({p}, {y}.as_mut_ptr().add(1), 1); {y}.as_mut_ptr().write({new()}); {y}.set_len(2); }}',
                f'if h % 2 == 0 {{ drop({p}.read()); }}', f'{{ let {y}: Option<{t}> = Some({p}.read()); if let Some(ref z) = {y} {{ h = m(h, 5); }} }}',
                f'drop(Box::from_raw(Box::into_raw(Box::new({p}.read())) as *mut ManuallyDrop<{t}>));']
                + [f'{{ let {taken} = {p}.read(); }}'] * 2 * bool(taken)))
            self.put(f'h = m(h, {o}.get());')
            if self.armed and u is BOOL and at is not None and rng.random() < 0.5:
                self.put(f'*(&raw mut (*{p}){at}.{x} as *mut u8) = {rng.randrange(2, 256)};')
                self.done = True
        return True

    @staticmethod
    def at_start(t):
        return (path for path, o, u, _ in t.paths(2) if o == 0 and t.size)

    def do_literal(self):
        """The storage of a string, or of another constant to which a reference is made"""
        rng = self.rng
        r, k = self.fresh('r'), rng.random()
        if k < 0.6:
            n = rng.randrange(1, 9)
            said = ''.join(rng.choice('abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789') for _ in range(n))
            s = Storage(r, 'static', n, 1, list(said.encode()))
            if k < 0.25:
                self.put(f'let {r}: &\'static str = "{said}";')
                t, text = slice_of(U8, n), f'{r}.as_bytes()'
                p = Pointer(f'({r} as *const str as *const [u8])' if rng.random() < 0.5 else f'(&raw const *{text})', 'raw', False, t, s, 0)
            else:
                t = array(U8, n) if k < 0.45 else slice_of(U8, n)
                self.put(f'let {r}: &\'static {self.name(t)} = b"{said}";')
                p = Pointer(r, 'ref', False, t, s, 0)
        else:
            # What is in a constant has to be a constant, too.
            t = rng.choice([t for t in self.types if t.size and not t.cells() and all(u.kind != 'ptr' for u in t.all())])
            pool, self.pool = self.pool, []
            value, bs = self.value(t)
            self.pool = pool
            if '::uninit()' in value:
                return False
            n = rng.randrange(1, 4) if rng.random() < 0.4 else 0
            s = Storage(r, 'static', t.size * max(n, 1), t.align, bs * max(n, 1))
            there, value = f'[{self.name(t)}; {n}]' if n else self.name(t), f'[{", ".join([value] * n)}]' if n else value
            if '(' in value or "'" in value or value.count('{') > 1 or rng.random() < 0.4:
                # Lean only makes simple values constants by itself.
                c = self.fresh('K')
                self.functions.append(f'const {c}: {there} = {value};\n')
                value = c
            self.put(f'let {r}: &\'static {f"[{self.name(t)}]" if n and rng.random() < 0.6 else there} = &{value};')
            p = Pointer(r, 'ref', False, slice_of(t, n) if n else t, s, 0)
        s.readonly = True
        if p.kind == 'ref':
            p.tag = s.borrow(None, 0, s.size, False)
        self.add(p)
        return True

    def do_function(self):
        """A function is called through a pointer with other types for its arguments."""
        rng = self.rng
        if self.depth:
            return False
        same = [['u8'], ['i8'], ['u16'], ['i16'], ['u32', 'char'], ['i32'], ['u64', 'usize'], ['i64', 'isize']]
        f, g, params, types, args, use = self.fresh('f'), self.fresh('g'), [], [], [], []
        for x in 'abc'[:rng.randrange(1, 4)]:
            q = self.find('r', [U8, INTS['u16'], INTS['u32'], INTS['i32'], INTS['u64']], quiet=True) if rng.random() < 0.6 else None
            if q:
                t, w = q.type.name, rng.choice([q.type.name] * 3 + ['u8', '()', '[u32; 2]'])
                self.read(q)
                raw = strip(q.text)
                forms = [('*const {}', '(*{}) as u64', '{} as *const {}'), ('*mut {}', '(*{}) as u64', '{} as *mut {}'),
                         ('NonNull<{}>', '(*{}.as_ptr()) as u64', 'NonNull::new_unchecked({} as *mut {})'),
                         ('Option<NonNull<{}>>', '(*{}.unwrap().as_ptr()) as u64', 'NonNull::new({} as *mut {})')]
                refs = [('&{}', '(*{}) as u64', '&*({} as *const {})'), ('Option<&{}>', '(*{}.unwrap()) as u64', 'Some(&*({} as *const {}))')]
                there, here = rng.choice(forms + refs), rng.choice(forms + refs * (w == t))
                params.append(f'{x}: {there[0].format(t)}')
                types.append(here[0].format(w))
                args.append(here[2].format(q.text if raw != q.text else raw, w))
                use.append(there[1].format(x))
            else:
                family = rng.choice(same)
                there, here, n = rng.choice(family), rng.choice(family), rng.randrange(48, 91)
                value, wrap = f"'{chr(n)}'" if here == 'char' else f'{n}{here}', rng.choice([''] * 4 + ['ManuallyDrop', 'MaybeUninit', 'Cell'])
                params.append(f'{x}: {there}')
                types.append(f'{wrap}<{here}>' if wrap else here)
                args.append(f'{wrap}::new({value})' if wrap else value)
                use.append(f'{x} as u64')
        family = rng.choice(same)
        there, here = rng.choice([t for t in family if t != 'char']), rng.choice(family)
        inside = f'(({" ^ ".join(f"({u})" for u in use)}) & 0x3f) as {there}'
        self.functions.append(f'unsafe fn {f}({", ".join(params)}) -> {there} {{\n    unsafe {{ {inside} }}\n}}\n')
        before = f'unsafe fn({", ".join(p.split(": ", 1)[1] for p in params)}) -> {there}'
        if self.armed and rng.random() < 0.7:
            # Another number of arguments, or one of another size
            self.done = True
            i = rng.randrange(len(types))
            if rng.random() < 0.5:
                types[i], args[i] = ('u128', '1u128') if rng.random() < 0.5 else ('(u8, u64)', '(1, 2)')
            elif rng.random() < 0.5:
                types.append('u32')
                args.append('1')
            else:
                del types[i], args[i]
        after = f'unsafe fn({", ".join(types)}) -> {here}'
        self.put(f'let {g}: {after} = ' + rng.choice([
            f'mem::transmute::<{before}, {after}>({f});', f'mem::transmute::<*const (), {after}>({f} as *const ());',
            f'mem::transmute::<{before}, Option<{after}>>({f}).unwrap();', f'mem::transmute_copy::<{before}, {after}>(&({f} as {before}));']))
        if rng.random() < 0.3:
            k = self.fresh('g')
            self.put(f'let {k}: {after} = {g}; h = m(h, ptr::fn_addr_eq({g}, {k}) as u64);')
        self.put(f'h = m(h, {g}({", ".join(args)}) as u64);')
        return True

    def do_look(self):
        """The `Drop` of a part uses the whole value through another pointer."""
        rng = self.rng
        if self.depth:
            return False
        k, w, o, q, v, p = (self.fresh(x) for x in ('L', 'M', 'o', 'p', 'x', 'p'))
        t = rng.choice([U8, INTS['u16'], INTS['u32'], INTS['u64']])
        looks = ['s = s * 7 + (*self.all).x as u64;', 's = s * 7 + (*self.all).y as u64;', 's = s * 7 + (*self.all).l.n as u64;', 's = s * 7 + self.n as u64;',
                 '(*self.all).x = 9;', '(*self.all).y = 8;', '(*self.all).l.n = 7;', 'self.n = 6;', 'let r: &u32 = &(*self.all).x; s = s * 7 + *r as u64;',
                 f'let r: &mut {t.name} = &mut (*self.all).y; *r = 5;', f'let r: &{w} = &*self.all; s = s * 7 + r.y as u64;', f'let r: &mut {w} = &mut *self.all; r.x = 4;']
        inside = ' '.join(rng.choice(looks) for _ in range(rng.randrange(1, 4)))
        parts = ['x: u32', f'l: {k}', f'y: {t.name}']
        rng.shuffle(parts)
        self.declared.append(f'pub struct {k} {{ n: u32, all: *mut {w}, out: *mut u64 }}\npub struct {w} {{ {", ".join(parts)} }}\n'
                             f'impl Drop for {k} {{ fn drop(&mut self) {{ unsafe {{ let mut s: u64 = *self.out; {inside} *self.out = s + 1; }} }} }}')
        new = lambda at: f'{w} {{ x: {rng.randrange(1, 50)}, l: {k} {{ n: {rng.randrange(1, 50)}, all: {at}, out: {q} }}, y: {rng.randrange(1, 50)} }}'
        self.put(f'let mut {o}: u64 = 1;')
        self.put(f'let {q}: *mut u64 = &raw mut {o};')
        a, b = self.fresh('p'), self.fresh('b')
        kind = rng.choice(['manual', 'manual', 'box', 'vec', 'rc', 'scope'])
        ends = [f'ptr::drop_in_place({p});', f'ptr::drop_in_place(&raw mut (*{p}).l);', f'drop({p}.read());', f'*{p} = {new(p)};',
                f'(*{p}).l = {k} {{ n: 3, all: {p}, out: {q} }};', f'drop(mem::replace(&mut *{p}, {new(p)}));', f'{{ let {b}: {w} = {p}.read(); }}']
        if kind == 'manual':
            self.put(f'let mut {v}: ManuallyDrop<{w}> = ManuallyDrop::new({new("ptr::null_mut()")});')
            self.put(f'let {p}: *mut {w} = &raw mut *{v};')
            ends += [f'ManuallyDrop::drop(&mut *({p} as *mut ManuallyDrop<{w}>));']
        elif kind == 'box':
            self.put(f'let {p}: *mut {w} = Box::into_raw(Box::new({new("ptr::null_mut()")}));')
            ends += [f'{{ let {b}: Box<{w}> = Box::from_raw({p}); mem::forget({b}); }}']
        elif kind == 'vec':
            self.put(f'let mut {v}: Vec<{w}> = vec![{new("ptr::null_mut()")}, {new("ptr::null_mut()")}];')
            self.put(f'let {p}: *mut {w} = {v}.as_mut_ptr(){rng.choice(["", ".add(1)"])};')
        elif kind == 'rc':
            self.put(f'let {v}: Rc<{w}> = Rc::new({new("ptr::null_mut()")});')
            self.put(f'let {p}: *mut {w} = Rc::as_ptr(&{v}) as *mut {w};')
        else:
            self.put(f'let mut {v}: {w} = {new("ptr::null_mut()")};')
            self.put(f'let {p}: *mut {w} = &raw mut {v};')
        number = self.fresh('n')
        self.put(f'let {a}: *mut {w} = ' + rng.choice([p, p, f'&raw mut *(&mut *{p})', f'{{ let {number}: usize = {p} as usize; {number} as *mut {w} }}']) + ';')
        for i in '01' if kind == 'vec' else ' ':
            at = f'(*{v}.as_mut_ptr().add({i}))' if kind == 'vec' else f'(*{p})'
            self.put(f'{at}.l.all = {a};')
        if kind != 'rc' and kind != 'scope':
            for _ in range(rng.randrange(1, 4)):
                self.put(rng.choice(ends))
                self.put(f'h = m(h, *{q});')
        elif rng.random() < 0.6:
            self.put(rng.choice(ends[3:5]))
        if kind in ('vec', 'rc') and rng.random() < 0.8:
            self.put(f'drop({v});')
        elif kind == 'scope' and rng.random() < 0.3 and not (
                'parts of moved storage' in OPEN and re.search(r'\w = \d;|&mut', inside.replace('self.n = 6;', ''))):
            self.put(f'drop({v});')
            self.moved_out |= bool(re.search(r'\+ (\(\*self|r\.y|\*r)', inside))
        elif kind == 'box' and rng.random() < 0.5:
            self.put(rng.choice([f'drop(Box::from_raw({p}));', f'let {b}: Box<{w}> = Box::from_raw({p}); drop({b});', f'{{ let {b}: Box<{w}> = Box::from_raw({p}); }}',
                                 f'let {b}: {w} = *Box::from_raw({p}); drop({b});']))
        self.put(f'h = m(h, *{q});')
        return True

    def do_nothing(self):
        """Accesses of no bytes: any aligned pointer will do, also one to a storage that has ended."""
        rng = self.rng
        def anywhere(t):
            pool = [p for p in self.pool if p.kind == 'raw' and p.owner is None and p.offset % t.align == 0 and p.store.align % t.align == 0]
            dead = [p for p in pool if not p.store.live]
            if pool and rng.random() < 0.7:
                p = rng.choice(dead if dead and rng.random() < 0.6 else pool)
                text, back = f'({p.text} as *mut {t.name})', rng.randrange(-3, 40)
                return text if rng.random() < 0.6 or not t.size else f'{text}.wrapping_offset({back})'
            return rng.choice([f'(id({t.align * rng.randrange(1, 9)}) as *mut {t.name})', f'NonNull::<{t.name}>::dangling().as_ptr()',
                               f'ptr::without_provenance_mut::<{t.name}>({t.align * 4})'])
        t = rng.choice([U8, INTS['u16'], INTS['u32'], INTS['u64'], *[t for t in self.types if t.size]])
        z = rng.choice(EMPTY + [t for t in self.named if not t.size] * 3)
        for u in (t, z):
            self.name(u)
        null = f'(id(0) as *mut {t.name})'
        a, b = (null if rng.random() < 0.2 else anywhere(t) for _ in 'ab')
        c, d, x, n = anywhere(z), anywhere(z), self.fresh('r'), rng.randrange(0, 4)
        value, none = self.value(z)[0], f'(id(0) as *mut {z.name})'
        if self.armed and rng.random() < 0.5:
            odd = f'(id({t.align * 3 + 1}) as *mut {t.name})'
            self.put(rng.choice([f'ptr::drop_in_place({strip(none)});', f'let {x}: &{z.name} = &*{none};', f'let {x}: &[{t.name}] = std::slice::from_raw_parts({null}, 0);',
                                 f'ptr::drop_in_place(ptr::slice_from_raw_parts_mut({null}, 0));'] + [
                                 f'ptr::copy({odd}, {b}, 0);', f'ptr::copy_nonoverlapping({a}, {odd}, 0);'] * (t.align > 1)))
            self.done = True
            return True
        s = rng.choice([t for t in self.types if t.kind in ('struct', 'tuple', 'array', 'union') and any(self.at_start(t))] or [None])
        if s and rng.random() < 0.5:
            # A part at the offset 0 has the address of the whole, wherever that is.
            part, p = rng.choice(list(self.at_start(s))), self.fresh('p')
            self.name(s)
            self.put(f'let {p}: *mut {s.name} = {rng.choice([f"id(0) as *mut {s.name}", strip(anywhere(s))])};')
            self.put(rng.choice([f'h = m(h, (&raw const (*{p}){part} as *const u8 == {p} as *const u8) as u64);',
                                 f'h = m(h, (ptr::addr_of_mut!((*{p}){part}) as *const u8 == {p} as *const u8) as u64);']))
            return True
        c, d = (none if rng.random() < 0.25 else q for q in (c, d))
        some = c if c != none else anywhere(z)
        self.put(rng.choice([
            f'ptr::copy({strip(a)}, {strip(b)}, 0);', f'ptr::copy_nonoverlapping({strip(a)}, {strip(b)}, 0);', f'ptr::write_bytes({strip(a)}, 1, 0);',
            f'ptr::swap_nonoverlapping({strip(a)}, {strip(b)}, 0);', f'h = m(h, ({a}.add(0) == {a}) as u64);', f'h = m(h, {a}.offset_from({a}) as u64);',
            f'let {x}: &[{t.name}] = std::slice::from_raw_parts({anywhere(t)}, 0); h = m(h, {x}.len() as u64);',
            f'let {x}: &mut [{t.name}] = std::slice::from_raw_parts_mut({anywhere(t)}, 0); for x in {x}.iter() {{ h = m(h, 1); }}',
            f'*{c} = {value};', f'let {x}: {z.name} = *{c};', f'{c}.write({value});', f'let {x}: {z.name} = ptr::read({strip(c)});',
            f'ptr::swap({strip(c)}, {strip(d)});', f'ptr::copy({strip(c)}, {strip(d)}, {n});', f'let {x}: {z.name} = {c}.replace({value});',
            f'let {x}: &mut {z.name} = &mut *{some}; *{x} = {value};', f'let {x}: &{z.name} = &*{some}; h = m(h, mem::size_of_val({x}) as u64);',
            f'ptr::drop_in_place({strip(some)});', f'mem::swap(&mut *{some}, &mut *{anywhere(z)});', f'let {x}: Box<{z.name}> = Box::from_raw({strip(some)});',
            f'let {x}: ManuallyDrop<Vec<{t.name}>> = ManuallyDrop::new(Vec::from_raw_parts({anywhere(t)}, 0, 0)); h = m(h, {x}.len() as u64);']))
        return True

    def do_box(self):
        """A block of the heap is a box for a while."""
        rng = self.rng
        pool = [p for p in self.pool if p.store.kind in ('box', 'alloc') and p.store.live and p.kind == 'raw' and p.mut and p.offset == 0
                and p.type.size == p.store.size and p.type.align == p.store.align and p.type.kind != 'slice'
                and p.store.access(p.tag, 0, p.store.size, True, True)]
        if not pool:
            return False
        p = rng.choice(pool)
        s, t = p.store, p.type
        tag, r, q = s.borrow(p.tag, 0, s.size, True), rng.random(), self.fresh('p')
        if s.size and rng.random() < 0.3:
            t = self.twin(s.size, s.align) or t
            if t is not p.type:
                p = Pointer(f'{p.text} as *mut {t.name}', 'raw', True, t, s, 0, p.tag)
        name = self.name(t)
        if r < 0.3:
            self.put(f'let mut {q}: *mut {name} = Box::into_raw(Box::from_raw({p.text}));')
        elif r < 0.6:
            b = self.fresh('b')
            self.put(f'let mut {b}: ManuallyDrop<Box<{name}>> = ManuallyDrop::new(Box::from_raw({p.text}));')
            self.pool.append(Pointer(f'(**{b})', 'place', True, t, s, 0, tag))
            return True
        else:
            b, c = self.fresh('b'), self.fresh('b')
            self.put(f'let mut {b}: Box<{name}> = Box::from_raw({p.text});')
            if valid(t, s.bytes) and rng.random() < 0.5:
                self.show(t, f'*{b}', s.bytes)
            if rng.random() < 0.5:
                value, bs = self.value(t)
                if s.live and s.access(tag, 0, s.size, True, True):
                    self.put(f'*{b} = {value};')
                    s.access(tag, 0, s.size, True)
                    s.bytes[:] = bs
            if rng.random() < 0.3:
                self.put(f'let mut {c}: Box<{name}> = {b};')
                b, tag = c, s.borrow(tag, 0, s.size, True)
            self.put(f'let mut {q}: *mut {name} = {rng.choice(["Box::into_raw", "&raw mut *Box::leak"])}({b});')
        self.pool.append(Pointer(q, 'raw', True, t, s, 0, tag))
        return True

    def do_realloc(self):
        rng = self.rng
        pool = [p for p in self.pool if p.store.kind == 'alloc' and p.store.live and p.kind == 'raw' and p.offset == 0 and p.mut and
                p.type.kind != 'slice' and p.store.access(p.tag, 0, p.store.size, True, True)]
        if not pool or self.depth:
            return False
        p = rng.choice(pool)
        s, t = p.store, p.type
        size = max(1, rng.choice([s.size * 2, s.size + 1, s.size // 2, s.size + 8, s.size]))
        q, l = self.fresh('p'), self.fresh('l')
        self.put(f'let mut {q}: *mut {t.name} = realloc({p.text} as *mut u8, {s.layout}, {size}) as *mut {t.name};')
        self.put(f'let {l}: Layout = Layout::from_size_align({size}, {s.align}).unwrap();')
        new = Storage(q, 'alloc', size, s.align, (s.bytes + [None] * size)[:size])
        new.layout, s.live = l, False
        self.add(Pointer(q, 'raw', True, t if t.size <= size else U8, new, 0) if t.size <= size else
                 Pointer(f'({q} as *mut u8)', 'raw', True, U8, new, 0))
        return True

    def do_free(self):
        rng = self.rng
        bad = self.armed and not self.done
        pool = [p for p in self.pool if p.store.kind in ('alloc', 'box') and (p.store.live or bad) and p.kind == 'raw' and p.mut and p.store.size
                and (bad or p.offset == 0 and p.store.access(p.tag, 0, p.store.size, True, True))]
        if not pool or self.depth and not bad:
            return False
        p = rng.choice(pool)
        s = p.store
        if s.kind == 'box' and p.type.kind == 'slice':
            return False
        fine = p.offset == 0 and s.live and s.access(p.tag, 0, s.size, True, True)
        if s.kind == 'box':
            t = p.type
            fine = fine and t.size == s.size and t.align == s.align and valid(t, s.bytes)
            text = rng.choice([f'drop(Box::from_raw({p.text}));', f'dealloc({p.text} as *mut u8, Layout::from_size_align({s.size}, {s.align}).unwrap());'])
            if 'dealloc' in text:
                fine = p.offset == 0 and s.live and s.access(p.tag, 0, s.size, True, True)
        else:
            layout = f'Layout::from_size_align({s.size}, {s.align}).unwrap()' if self.depth else s.layout
            if bad and rng.random() < 0.3:
                layout, fine = f'Layout::from_size_align({s.size + rng.choice([0, 1])}, {s.align * 2}).unwrap()', False
            text = f'dealloc({p.text} as *mut u8, {layout});'
        if fine == bad:
            return False
        self.done = self.done or bad
        self.put(text)
        s.live = False
        return True

    def do_call(self):
        rng = self.rng
        if self.depth:
            return False
        arguments = []
        for _ in range(rng.randrange(1, 4)):
            ref = rng.random() < 0.55
            mut = rng.random() < 0.6
            q = self.find('ref' if ref else 'at', self.cells if ref and rng.random() < 0.3 else None, quiet=True, mut=mut and ref, where=(lambda p: not p.store.readonly) if mut and ref else None)
            if q and not (ref and mut and not self.good('w', q, q.type, q.offset, 1, True)):
                arguments.append((q, ref, mut))
        if not arguments:
            return False
        f, pool, lines, params, texts, borrows = self.fresh('f'), self.pool, self.lines, [], [], []
        self.pool, self.lines = [], ['let mut h: u64 = 0;']
        for q, ref, mut in arguments:
            x = self.fresh('q')
            tag = q.tag
            if ref:
                tag = q.store.borrow(q.tag, q.offset, q.type.size, mut, shared(q.type))
                tag.protected = True
                borrows.append((q.store, tag))
            p = Pointer(x, 'ref' if ref else 'raw', mut if ref else q.mut, q.type, q.store, q.offset, tag)
            self.pool.append(p)
            self.name(q.type)
            type_, text = p.rust_type(), f'&{"mut " * mut}*{q.text}' if ref else strip(q.text)
            if ref and q.given_place and not q.packed and not q.store.kind.startswith('static') and all(
                    a is q or a.store is not q.store for a, _, _ in arguments):
                text = f'&{"mut " * mut}{q.place()}'
            if ref and rng.random() < 0.15:
                type_, text, p.text = f'({type_}, u8)', f'({text}, 1)', f'{x}.0'
            params.append(f'{x}: {type_}')
            texts.append(text)
        here = list(self.stores)
        self.depth += 1
        self.steps(rng.randrange(1, 6))
        self.depth -= 1
        for s in self.stores:
            if s not in here and s.kind in ('local', 'boxed', 'vec', 'uninit'):
                s.live = False
        for s, tag in borrows:
            s.release(tag)
        inside = '\n        '.join(self.lines[1:] + ['h'])
        self.functions.append(f'unsafe fn {f}({", ".join(params)}) -> u64 {{\n    let mut h: u64 = 0;\n    unsafe {{\n        {inside}\n    }}\n}}\n')
        self.pool, self.lines = pool, lines
        self.put(f'h = m(h, {f}({", ".join(texts)}));')
        return True

    def do_closure(self):
        """A closure uses some of the storages, is called, and other pointers are used between the calls."""
        rng = self.rng
        if self.depth > 1:
            return False
        move, passed = rng.random() < 0.4, rng.choice(['', '', '', 'call_once', 'call_twice', 'read_between', 'write_between'])
        pool = [p for p in self.pool if p.store.live and p.type.size]
        inside, taken, blocked, borrows, gone, whole_ = [], set(), set(), [], [], []
        for p in rng.sample(pool, min(len(pool), rng.randrange(1, 4))):
            s, used, static = p.store, names(p.text) | names(p.given_place or ''), p.store.kind.startswith('static')
            if used & taken or not s.live:
                continue
            simple = p.kind == 'place' and (p.text.isalnum() or s.kind == 'boxed' and p.text == f'(*{s.name})')
            if move and p.kind == 'place' and not static and (not simple or p.owner or p.targets or s.kind == 'boxed' and self.depth):
                continue
            mut, tag = p.mut and rng.random() < 0.75, p.tag
            if p.kind == 'raw' or static:
                q = Pointer(p.text, p.kind, p.mut, p.type, s, p.offset, p.tag, p.given_place)
                q.borrowed = not move and p.kind == 'raw'
                if q.borrowed and not p.borrowed:
                    # The closure borrows the variable `p`, so what is behind it is not written in its way meanwhile.
                    blocked |= used
                    if p.text.isalnum() and rng.random() < 0.8:
                        x = self.fresh('p')
                        self.put(f'let {x}: *{p.word()} {self.name(p.type)} = {p.text};')
                        self.pool.append(Pointer(x, 'raw', p.mut, p.type, s, p.offset, p.tag))
            elif move and p.kind == 'place' and s.kind != 'boxed':
                # The closure has a copy.
                new = Storage(p.text, 'captured', p.type.size, p.type.align, self.bytes_at(p))
                s.access(p.tag, p.offset, p.type.size, False)
                q, mut = Pointer(p.text, 'place', True, p.type, new, 0, None, p.given_place), True
                whole_.append(f'&raw const {q.place()};')
            else:
                if not s.access(p.tag, p.offset, p.type.size, False, True):
                    continue
                blocked |= used
                if p.targets or p.owner:
                    q = Pointer(p.text, p.kind, mut, p.type, s, p.offset, p.tag, p.given_place)
                    q.owner, q.targets = p.owner, p.targets
                else:
                    tag = s.borrow(p.tag, p.offset, p.type.size, p.mut if move else mut, shared(p.type))
                    q = Pointer(p.text, p.kind, mut, p.type, s, p.offset, tag, p.given_place)
                    borrows.append((s, tag))
                    whole_.append(f'&raw {"mut" if mut else "const"} {q.place()};')
                if move and (s.kind == 'boxed' or p.mut):
                    gone.append((s, used))
            q.packed = p.packed
            taken |= used
            inside.append((q, mut))
        if not inside:
            return False
        if move and passed:
            for s, tag in borrows:
                tag.protected = True
        # The body
        shares = all(q.kind == 'raw' or q.store.kind.startswith('static') or not mut and not q.targets for q, mut in inside)
        pool, lines, here, old = self.pool, self.lines, list(self.stores), {id(b) for s in {q.store for q, _ in inside} for b in s.borrows}
        journal, Storage.journal = Storage.journal, []
        self.pool, self.lines = [q for q, _ in inside], rng.sample(whole_, len(whole_)) if rng.random() < 0.7 else []
        self.depth += 1
        self.steps(rng.randrange(1, 5))
        self.depth -= 1
        body, made, Storage.journal = self.lines, Storage.journal, journal
        self.pool, self.lines = pool, lines
        for s in self.stores:
            if s not in here and s.kind in ('local', 'boxed', 'vec', 'uninit'):
                s.live = False
        again = []
        for s, tag, o, n, write in made:
            while tag and tag is not ANY and id(tag) not in old:
                tag = tag.parent
            if s in here or s.kind == 'captured':
                again.append((s, tag, o, n, write))
            if journal is not None:
                journal.append((s, tag, o, n, write))
        body = '\n            '.join(['let mut h: u64 = 0;', *body, 'h'])
        text = f'{"move " * move}||{" -> u64" * (rng.random() < 0.7)} {{\n            {body}\n        }}'
        before = [bytes_ for q, _ in inside for bytes_ in [list(q.store.bytes)]]

        def once_more():
            """It can be called again: do what it does to the storages."""
            if self.done or not all(s.live and s.access(*a, True) for s, *a in again) or [q.store.bytes for q, _ in inside] != before and rng.random() < 0.5:
                if not self.armed or self.done or not all(s.live for s, *_ in again):
                    return False
                self.done = True
            for s, *a in again:
                s.access(*a)
            return True

        def finish():
            for s, tag in borrows:
                tag.protected = False
            for s, used in gone:
                self.pool = [p for p in self.pool if not used & (names(p.text) | names(p.given_place or ''))]
                if s.kind == 'boxed':
                    s.live = False
            return True

        if passed:
            if passed.endswith('between'):
                q = self.last_byte(inside, blocked, passed == 'write_between')
                if q and self.done is False:
                    q.store.access(q.tag, q.offset, 1, passed == 'write_between')
                    if passed == 'write_between':
                        q.store.bytes[q.offset] = 1
                    if once_more():
                        self.put(f'h = m(h, {passed}({text}, {strip(q.text)}));')
                        return finish()
                passed = 'call_once'
            if passed == 'call_twice' and not once_more():
                passed = 'call_once'
            self.put(f'h = m(h, {passed}({text}));')
            return finish()
        f = self.fresh('f')
        form = rng.choice(['plain'] * 5 + ['box', 'box', 'dyn', 'some', 'manual', 'uninit', 'tuple'] + ['shared box'] * 2 * shares)
        call, last = {'some': (f'{f}.as_mut().unwrap()()', f'{f}.unwrap()()'), 'manual': (f'(*{f})()', f'(*{f})()'), 'uninit': (f'({f}.assume_init_mut())()', f'({f}.assume_init_mut())()'),
                      'tuple': (f'({f}.0)()', f'({f}.0)()')}.get(form, (f'{f}()', f'{f}()'))
        self.put({'plain': f'let mut {f} = {text};', 'box': f'let mut {f}: Box<dyn FnMut() -> u64> = Box::new({text});', 'shared box': f'let {f}: Box<dyn Fn() -> u64> = Box::new({text});',
                  'dyn': f'let mut {f} = boxed({text});', 'some': f'let mut {f} = Some({text});', 'manual': f'let mut {f} = ManuallyDrop::new({text});',
                  'uninit': f'let mut {f} = MaybeUninit::new({text});', 'tuple': f'let mut {f} = ({text}, 1u8);'}[form])
        first = rng.random() < 0.7
        if first:
            self.put(f'h = m(h, {call});')
        for _ in range(rng.randrange(3 if first else 1, 4) - first):
            # Other pointers are used, and the closure again.
            pool, self.pool = self.pool, [p for p in self.pool if p.kind == 'raw' and not blocked & names(p.text)]
            count = len(self.pool)
            for _ in range(rng.randrange(3)):
                if self.pool and not self.done:
                    rng.choice([self.do_read, self.do_write, self.do_write, self.do_update, self.do_copy, self.new_pointer, self.new_reference])()
            self.pool = pool + self.pool[count:]
            if not once_more():
                break
            ways = [f'h = m(h, {call});'] * 3
            if form == 'plain':
                g = self.fresh('f')
                if rng.random() < 0.2:
                    self.put(f'let mut {g} = {rng.choice([f, f"give({f})"] if 'given closures' not in OPEN else [f])}; h = m(h, {g}());')
                    f, call = g, f'{g}()'
                    continue
                if once_more():
                    ways += [f'h = m(h, {x}(&mut {f}));' for x in ('call_dyn', 'call_generic')] + [f'h = m(h, call_shared(&{f}));'] * shares
                ways += [f'let mut {g} = bytes_of(&{f}); h = m(h, (*{g}.as_mut_ptr())());', f'let mut {g} = ManuallyDrop::new(ptr::read(&{f})); h = m(h, (*{g})());',
                         f'let {g}: unsafe fn(*mut ()) -> u64 = runner(&{f}); h = m(h, {g}(&raw mut {f} as *mut ()));']
            self.put(rng.choice(ways))
        if form in ('plain', 'some', 'tuple') and rng.random() < 0.5:
            self.put(f'h = m(h, mem::size_of_val(&{f}) as u64 * 16 + mem::align_of_val(&{f}) as u64);')
        elif 'box' in form and rng.random() < 0.5:
            self.put(f'h = m(h, mem::size_of_val(&*{f}) as u64);')
        if (form in ('box', 'shared box', 'dyn') or move) and form not in ('manual', 'uninit'):
            self.put(f'drop({f});')
        return finish()

    def last_byte(self, inside, blocked, write):
        """A pointer to a byte of what the closure uses, or of something else, that may be read or written now."""
        pool = [p for p in self.pool if p.kind == 'raw' and p.store.live and p.store.size and not blocked & names(p.text) and not (write and p.store.readonly)
                and (p.mut or not write)]
        for p in self.rng.sample(pool, len(pool)):
            o = self.rng.randrange(p.store.size)
            if isinstance(p.store.bytes[o], int) and p.store.access(p.tag, o, 1, write, True) and (p.type.kind != 'slice' and p.store.kind not in ('rc', 'refcell')):
                q = self.reach(p, o, U8)
                if q.tag is p.tag:
                    return q
        return None

    def do_returned(self):
        """A pointer that a closure gives comes from what the closure has captured."""
        rng = self.rng
        p = self.find('at', quiet=True, where=lambda p: p.store.live and p.kind in ('place', 'ref') and not p.targets and not p.store.kind.startswith('static'))
        if not p:
            return False
        q, name = self.fresh('p'), self.name(p.type)
        type_ = f'*{p.word()} {name}'
        self.put(f'let {q}: {type_} = ' + rng.choice([f'(|| {strip(p.text)})();', f'{{ let mut f = || {strip(p.text)}; f() }};', f'{{ let mut f: Box<dyn FnMut() -> {type_}> = Box::new(|| {strip(p.text)}); f(); f() }};']))
        s = p.store
        if s.access(p.tag, 0, 0, False, True):
            self.pool.append(Pointer(q, 'raw', p.mut, p.type, s, p.offset, p.tag))
        return True

    def do_owner(self):
        """Values that own a box, in memory that does not know it"""
        rng = self.rng
        n = rng.randrange(1, 100)
        t, value, out = rng.choice([
            ('Box<i32>', f'Box::new({n})', '*{}'), ('Option<Box<i32>>', f'Some(Box::new({n}))', 'match {} {{ Some(x) => *x, None => 0 }}'),
            ('(u8, Box<i32>)', f'(3, Box::new({n}))', '*{0}.1 + {0}.0 as i32'),
            ('[Option<Box<i32>>; 2]', f'[None, Some(Box::new({n}))]', 'match &{}[1] {{ Some(x) => **x, None => 0 }}')])
        a, b, c, v = (self.fresh(x) for x in 'abcv')
        size = {'Box<i32>': 8, 'Option<Box<i32>>': 8}.get(t, 16)
        self.put(f'let mut {a}: ManuallyDrop<{t}> = ManuallyDrop::new({value});')
        self.put(f'let mut {b}: MaybeUninit<{t}> = MaybeUninit::uninit();')
        move = rng.choice([
            f'ptr::copy_nonoverlapping(&raw const {a} as *const {t}, {b}.as_mut_ptr(), 1);',
            f'ptr::copy_nonoverlapping(&raw const {a} as *const u8, &raw mut {b} as *mut u8, {size});',
            f'for {c} in 0..{size} {{ *(&raw mut {b} as *mut MaybeUninit<u8>).add({c}) = *(&raw const {a} as *const MaybeUninit<u8>).add({c}); }}',
            f'for {c} in 0..{size // 8} {{ *(&raw mut {b} as *mut *mut u8).add({c}) = *(&raw const {a} as *const *mut u8).add({c}); }}'
            if t in ('Box<i32>', 'Option<Box<i32>>') else f'{b}.write(ManuallyDrop::take(&mut {a}));',
            f'{b} = mem::transmute::<ManuallyDrop<{t}>, MaybeUninit<{t}>>({a});',
            f'ptr::swap_nonoverlapping(&raw mut {a} as *mut MaybeUninit<u8>, &raw mut {b} as *mut MaybeUninit<u8>, {size});'])
        self.put(move)
        self.put(f'let {v}: {t} = {rng.choice([f"{b}.assume_init()", f"{b}.as_ptr().read()", f"ptr::read(&raw const {b} as *const {t})"])};')
        self.put(f'h = m(h, ({out.format(v)}) as u64);')
        return True

    def steps(self, count):
        rng = self.rng
        ops = [(self.new_storage, 3), (self.new_pointer, 9), (self.new_reference, 7), (self.do_read, 14), (self.do_write, 14),
               (self.do_update, 4), (self.do_copy, 8), (self.do_swap, 4), (self.do_fill, 3), (self.do_loop, 7), (self.do_transmute, 7),
               (self.do_bytes, 2), (self.do_zeroed, 1), (self.do_compare, 6), (self.do_slice, 5), (self.do_realloc, 6), (self.do_free, 2),
               (self.do_call, 6), (self.do_owner, 1), (self.do_split, 9), (self.do_cell, 40), (self.do_box, 5),
               (self.new_counted, 4), (self.do_counted, 30), (self.do_number, 25 if self.numbers else 4), (self.do_match, 14), (self.do_cycle, 1), (self.do_empty, 5), (self.do_overlap, 6),
               (self.new_behind, 9), (self.do_retype, 7), (self.do_vector, 9), (self.do_cells, 7), (self.do_drops, 3), (self.do_nothing, 5),
               (self.do_literal, 5), (self.do_function, 5), (self.do_look, 3),
               (self.do_slices, 6), (self.do_elements, 9), (self.do_atomic, 5), (self.do_stored_function, 4),
               (self.do_closure, 8), (self.do_returned, 2), (self.do_pointer_bytes, 9), (self.do_guards, 5), (self.do_arrays, 7), (self.do_question, 5), (self.do_moved, 3)]
        kinds = [op for op, _ in ops]
        more = {'numbers': {self.do_number: 40, self.new_reference: 25, self.do_call: 15, self.do_pointer_bytes: 30}, 'match': {self.do_match: 70, self.do_write: 25},
                'owners': {self.new_counted: 25, self.do_counted: 130, self.do_cycle: 5}, 'empty': {self.do_empty: 50, self.new_storage: 15},
                'retyped': {self.new_storage: 12, self.do_retype: 60, self.do_vector: 45, self.new_counted: 35, self.do_box: 20, self.do_cells: 30, self.do_cell: 60},
                'drops': {self.do_drops: 60, self.do_look: 60}, 'nothing': {self.do_nothing: 130, self.do_free: 25, self.do_realloc: 15},
                'closures': {self.do_closure: 90, self.do_returned: 10, self.new_storage: 8, self.new_pointer: 25}, 'constants': {self.do_literal: 60, self.do_function: 60}, 'parts': {self.do_guards: 120, self.do_arrays: 80, self.do_question: 50, self.do_moved: 50, self.new_pointer: 25, self.do_write: 40},
                'slices': {self.do_split: 60, self.do_slices: 60, self.do_slice: 20, self.new_pointer: 20},
                'methods': {self.new_storage: 10, self.do_vector: 25, self.do_elements: 110, self.do_atomic: 50, self.do_stored_function: 25, self.do_slices: 25},
                'behind': {self.new_behind: 50, self.new_storage: 8, self.new_pointer: 25, self.do_read: 35, self.do_write: 50, self.do_update: 30,
                           self.new_counted: 45, self.do_counted: 45, self.do_call: 20}}
        weights = [more.get(self.theme, {}).get(op, w) for op, w in ops]
        while count > 0 and not self.done:
            before = len(self.lines)
            if rng.choices(kinds, weights)[0]() or len(self.lines) > before:
                count -= 1

    def finish(self):
        """Look at all that is left, and free it."""
        for s in self.stores:
            ps = [p for p in self.pool if p.store is s and s.access(p.tag, 0, s.size, False, True)]
            if not s.live or self.done:
                continue
            if ps:
                p = ps[0]
                self.armed = False
                o = 0
                x = self.fresh('z')
                self.put(f'let {x}: *const u8 = {strip(self.reach(p, 0, U8).text)};')
                while o < s.size:
                    b = s.bytes[o]
                    q = whole(s.bytes[o:o + 8]) if isinstance(b, tuple) and b[1] == 0 and o + 8 <= s.size else None
                    n = 1
                    while isinstance(b, int) and o + n < s.size and isinstance(s.bytes[o + n], int):
                        n += 1
                    if isinstance(b, int):
                        i = self.fresh('i')
                        self.put(f'for {i} in {o}..{o + n} {{ h = m(h, *{x}.add({i}) as u64); }}' if n > 1 else f'h = m(h, *{x}.add({o}) as u64);')
                    elif q and q.type.kind != 'slice' and q.store.live and q.offset >= 0:
                        n = 8
                        self.put(f'h = m(h, (({x}.add({o}) as *const *const {self.name(q.type)}).read_unaligned(){thin(q.type)} == '
                                 f'{self.last(q)}{thin(q.type)}) as u64);')
                    o += n
                s.access(p.tag, 0, s.size, False)
        for s in self.stores:
            if s.live and s.kind in ('alloc', 'box') and s.size and not self.done:
                p = next((p for p in self.pool if p.store is s and p.kind == 'raw' and p.offset == 0 and p.mut and
                          s.access(p.tag, 0, s.size, True, True)), None)
                if p:
                    layout = s.layout or f'Layout::from_size_align({s.size}, {s.align}).unwrap()'
                    self.put(f'dealloc({p.text} as *mut u8, {layout});')

    def last(self, q):
        """A pointer to the same place as `q`, from the pool if possible."""
        for p in self.pool:
            if p.store is q.store:
                return f'{p.raw()} as *const u8 as *const {q.type.name}' if p.offset == q.offset else \
                    f'({p.raw()} as *const u8).wrapping_offset({q.offset - p.offset}) as *const {q.type.name}'
        return f'(&raw const {q.store.name} as *const u8).wrapping_offset({q.offset}) as *const {q.type.name}' \
            if q.store.kind.startswith('static') else 'ptr::null()'

    def text(self):
        rng = self.rng
        self.declared = []
        while not self.stores or rng.random() < 0.5:
            self.new_storage()
        count = rng.randrange(3, 24 if self.theme else 16)
        if self.fault:
            before = rng.randrange(count)
            self.steps(before)
            self.armed = True
            self.steps(4)
        else:
            self.steps(count)
        self.finish()
        inside = '\n        '.join(self.lines)
        main = f'pub fn case_{self.number}() -> u64 {{\n    let mut h: u64 = 0;\n    unsafe {{\n        {inside}\n    }}\n    h\n}}\n'
        said = '\n'.join([main, *self.functions])
        self.functions[:0] = [text + '\n' for name, text in HELPERS.items() if re.search(rf'\b{name}\(', said)]
        return '\n'.join([HEADER, *self.declared, '', *self.statics, '', *self.functions, main])


def thin(t):
    """The cast of a pointer to a `t` that is compared."""
    return ' as *const u8' if t.kind == 'array' and 'pointers to arrays' in OPEN else ''


def names(text):
    """The variables in a text."""
    return {x for x in re.findall(r'\b[a-z]\d+\b', text) if x not in INTS}


def strip(text):
    """Without the brackets around all of it."""
    if text[0] == '(' and text[-1] == ')':
        depth = 0
        for i, c in enumerate(text):
            depth += (c == '(') - (c == ')')
            if not depth:
                return text[1:-1] if i == len(text) - 1 else text
    return text


# ---------------------------------------------------------------- runs

def miri(*more):
    command = [str(x) for x in MIRI]
    if 'MIRI_SYSROOT' in os.environ:
        command[command.index('--sysroot') + 1] = os.environ['MIRI_SYSROOT']
    return [*command, *more]


def with_miri(directory, texts, *more):
    """What Miri says about programs that are run by one process: for each a list of outcomes, one of which has to
    be the one of Lean, and the message. A program that is undefined ends the process, so the rest is started again."""
    names = [re.search(r'pub fn (case_\w+)\(\)', text)[1] for text in texts]
    path = directory / f'batch_{names[0]}.rs'
    path.write_text(''.join(f'mod p{i} {{\n{text}\n}}\n' for i, text in enumerate(texts)) +
                    'fn main() {\n    let start: usize = std::env::var("START").unwrap().parse().unwrap();\n' + ''.join(
                        f'    if start <= {i} {{ println!("@{i} u64 {{}}", p{i}::{name}()); }}\n' for i, name in enumerate(names)) + '}\n')
    results = []
    while len(results) < len(texts):
        try:
            done = subprocess.run(miri(f'-Zmiri-env-set=START={len(results)}', *more, path.absolute()), text=True, capture_output=True, timeout=300, cwd=directory)
            out, err = done.stdout, done.stderr
        except subprocess.TimeoutExpired:
            out, err = '', 'timeout'
        said = re.findall(r'^@\d+ (.*)$', out, flags=re.M)
        results += [([x], '') for x in said]
        if len(results) < len(texts):
            message, kinds = undefined(err)
            # A pointer that was a number has no storage for Miri if the storage has ended, too.
            if '<wildcard>' in message:
                kinds = ['alias']
            elif '[noalloc]' in message and ' as usize ' in texts[len(results)]:
                kinds = ['null', 'dangling']
            # The library checks some conditions before the operation.
            elif 'unsafe precondition(s) violated' in err:
                kinds = ['align', 'null', 'dangling', 'bounds', 'alias', 'readonly', 'other']
            if not kinds and len(texts) > 1 and not said and 'panicked' not in err:  # not a program: find the one that is wrong
                return results + [with_miri(directory, [text], *more)[0] for text in texts[len(results):]]
            results.append(([f'ub {k}' for k in kinds] or ['panic'] * ('panicked' in err), message))
    return results


def with_lean(directory, text):
    name = re.search(r'pub fn (case_\w+)\(\)', text)[1]
    path = directory / f'{name}.rs'
    path.write_text(text)
    try:
        done = subprocess.run([LEAN / '.lake/build/bin/rustlight', path, name], text=True, capture_output=True, timeout=60)
    except subprocess.TimeoutExpired:
        return 'timeout'
    lean = done.stdout.strip().partition('\t')[2] or done.stderr.strip()[:200] or 'no outcome'
    return 'panic' if lean.startswith('panic') else lean.removesuffix(', leaks')


def programs(count, seed):
    return [p.text() for p in generate(count, seed)]


def generate(count, seed):
    types = Types(random.Random(seed), 20 + min(count, 600) // 3)
    return [Program(random.Random(f'{seed} {i}'), i, types) for i in range(count)]


def main():
    count = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    made = generate(count, seed)
    texts = [p.text() for p in made]
    if len(sys.argv) > 3:
        return print(texts[int(sys.argv[3])])
    tally = collections.Counter()
    with tempfile.TemporaryDirectory() as directory, ThreadPoolExecutor(WORKERS) as pool:
        directory = pathlib.Path(directory)

        def outcomes(start):
            part = texts[start:start + BATCH]
            leans = [with_lean(directory, text) for text in part]
            miris = with_miri(directory, part)
            # What depends on the addresses says nothing.
            again = [i for i, (lean, (x, _)) in enumerate(zip(leans, miris)) if x and lean not in x]
            other = with_miri(directory, [part[i] for i in again], '-Zmiri-seed=7') if again else []
            for i, (x, message) in zip(again, other):
                if x != miris[i][0]:
                    miris[i] = ([], f'the outcome depends on the seed: {miris[i][0]} {x} {message}')
            return zip(range(start, start + BATCH), leans, miris)

        for i, lean, (said, message) in (x for xs in pool.map(outcomes, range(0, count, BATCH)) for x in xs):
            # Whether Miri looks at the bounds of a static first depends on the parts in which rustc does the write.
            outside = {'ub bounds', 'ub null', 'ub dangling'}
            if 'static ' in texts[i] and (lean == 'ub readonly' and set(said) & outside or lean in outside and 'ub readonly' in said):
                lean = said[0]
            if not said:
                tally['left out'] += 1
                print(f'case_{i}: not a program for Miri: {message[:600]}')
                continue
            tally['undefined'] += said[0].startswith('ub')
            if lean.startswith('refused'):
                tally['refused'] += 1
                print(f'case_{i}: {lean}')
            elif lean == 'ub alias' and not said[0].startswith('ub') and any(s.one_source for s in made[i].stores):
                tally['one source'] += 1
                print(f'case_{i}: Miri: {said[0]}\n    Lean: {lean}, accepted: no single pointer allows the access through a number')
            elif lean == 'ub uninit' and lean not in said and made[i].moved_out:
                tally['moved out'] += 1
                print(f'case_{i}: Miri: {said[0]}\n    Lean: {lean}, accepted: the storage of a moved value is read')
            elif lean == 'ub null' and said[0] in ('ub align', *[x for x in said if not x.startswith('ub')]) and made[i].only_number:
                tally['only number'] += 1
                print(f'case_{i}: Miri: {said[0]}\n    Lean: {lean}, accepted: a reference in a `ManuallyDrop` is only a number')
            elif lean not in said:
                tally['other kinds' if lean.startswith('ub') and said[0].startswith('ub') else 'differences'] += 1
                print(f'case_{i}: Miri: {said[0]}  {message}\n    Lean: {lean}')
    print(f'{count} programs,', ', '.join(f'{tally[x]} {x}' for x in (
        'undefined', 'differences', 'one source', 'moved out', 'only number', 'other kinds', 'refused', 'left out')))
    # If Miri ran nothing, nothing was compared.
    return 1 if tally['differences'] or tally['left out'] == count else 0


if __name__ == '__main__':
    sys.exit(main())
