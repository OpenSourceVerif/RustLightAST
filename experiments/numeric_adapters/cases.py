"""Select validated Rust inputs and keep output keys tied to the full grid."""
from pathlib import Path
import json
import sys

native,dest = map(lambda s: Path(s).resolve(),sys.argv[1:])
dest.mkdir()
profiles = ['peano','bigint','u128']
grid = (native/'grid.tsv').read_text().splitlines()
with (dest/'jobs.tsv').open('w') as jobs:
    for row in json.loads((native/'inputs.json').read_text()):
        profile,stage,mode = row['test'].split('-')
        if mode!='generated':
            continue
        package = row['package']
        path = dest / (row['test']+'.tsv')
        with path.open('w') as out:
            for s in grid:
                key,p,label,x,y,z = s.split('\t')
                if p!=profile or label not in ('count','less','delta','branch'):
                    continue
                name = 'peano_' + ('compare' if label=='less' else label)
                inputs = {'count':[x], 'delta':[x,y], 'branch':[x,y,z], 'less':[x,y]}[label]
                print(key,name,*inputs,sep='\t',file=out)
        print(stage,profiles.index(profile),package,path,sep='\t',file=jobs)
