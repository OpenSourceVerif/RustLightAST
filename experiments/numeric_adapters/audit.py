"""Audit both independent observation paths, without awarding proof credit."""
from collections import Counter
from pathlib import Path
import csv
import sys

native, model = (Path(arg).resolve() for arg in sys.argv[1:])
def table(path):
    with path.open() as f:
        yield from csv.reader(f, delimiter='\t')

grid = list(table(native/'grid.tsv'))
assert [int(row[0]) for row in grid] == list(range(len(grid)))
assert len({tuple(row[1:]) for row in grid}) == len(grid)
assert len(grid) == 38523
for s in ('1','2'):
    assert (model/'model.tsv').read_bytes()==(native/f'stage{s}.tsv').read_bytes()
expected = dict(table(model/'model.tsv'))
assert len(expected)==len(grid)
outcomes=Counter()
by_op=Counter()
needed=set()
calls={'branch','count','less','delta'}
for key,p,op,*_ in grid:
    tag=expected[key].split()[0]
    assert tag in {'panic','bool','value','pair'}
    if tag=='panic':
        assert p=='u128'
    outcomes[p,tag]+=1
    by_op[p,op,tag]+=1
    if op in calls:
        needed.update((s,key) for s in ('1','2'))

seen=set()
bodies=Counter()
mismatches=[]
for stage,key,observed in table(model/'bodies.tsv'):
    assert (stage,key) in needed and (stage,key) not in seen
    seen.add((stage,key))
    _,p,op,*args=grid[int(key)]
    bodies[stage,p,op,observed.split()[0]]+=1
    if expected[key]!=observed:
        mismatches.append((stage,key,p,op,*args,expected[key],observed))
assert seen==needed
def emit(fn,fields,rows):
    with (model/fn).open('w') as h:
        writer=csv.writer(h,delimiter='\t',lineterminator='\n')
        writer.writerow(fields.split())
        writer.writerows(rows)
emit('differences.tsv','stage key profile call x y z model actual',mismatches)
emit('summary.tsv','profile call outcome rows',((*k,v) for k,v in sorted(by_op.items())))
emit('body-summary.tsv','stage profile call outcome rows',((*k,v) for k,v in sorted(bodies.items())))
print('primitive and composite grid per stage',len(expected),outcomes)
print('unmodified generated function bodies per stage',len(needed)//2)
for stage in ('1','2'):
    for p in ('peano','bigint','u128'):
        results=Counter()
        for (s,a,op,t),n in bodies.items():
            if s==stage and a==p:
                results[t]+=n
        print('body',stage,p,sum(results.values()),results)
print('body mismatches',len(mismatches))
assert not mismatches
assert len(needed)==21534
print('Both Rust stages agree with Isabelle on every row. No proof credit.')
