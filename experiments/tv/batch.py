#!/usr/bin/env python3
"""Replay the RustLight preflight on a selection of immutable, built translations."""
import argparse
import json
from pathlib import Path
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "tools/tv"))
from verify import OPTIONS, SESSIONS, WORK, execute, identity, sha, tree, write


def packages(args):
    manifest = args.manifest.resolve()
    ids = set()
    for line in manifest.read_text().splitlines():
        row = json.loads(line)
        if row['id'] in ids:
            raise ValueError("Duplicate record: " + row['id'])
        ids.add(row['id'])
        if any(getattr(args, key) and row[key] not in getattr(args, key)
               for key in ('dataset', 'stage', 'adapter', 'theory')):
            continue
        entries = [e for e in row['entries'] if not args.constant or e['constant'] in args.constant]
        if not entries:
            continue
        source = manifest.parent / row['source']
        pkg = (manifest.parent / row['package']).resolve()
        if sha(source) != row['source_sha256'] or json.loads(source.read_text())['entries'] != row['entries']:
            raise ValueError("Source inventory changed: " + row['id'])
        if (identity(dict(src=tree(pkg/'src'), manifest=sha(pkg/'Cargo.toml'))) != row['sha256']
                or sha(pkg/'Cargo.lock') != row['lock_sha256']):
            raise ValueError("Translation changed: " + row['id'])
        paths = [(e['module'], e['name']) for e in entries]
        if any(not s or s.splitlines() != [s] or '\t' in s for p in paths for s in p):
            raise ValueError("Invalid module or function in " + row['id'])
        key = identity([row['sha256'], row['lock_sha256'], paths])
        yield row | dict(entries=entries, probe=key, package=str(pkg))


def preflight(args, run):
    selected = list(packages(args))
    if not selected:
        raise ValueError("No matching entry")
    write(run/'selection.json', selected)
    out = run/'out'
    out.mkdir()
    unique = {r['probe']: r for r in selected}
    lines = []
    for key, r in unique.items():
        path = run/(key+'.entries')
        path.write_text(''.join(e['module']+'\t'+e['name']+'\n' for e in r['entries']))
        lines.append('\t'.join((key, r['package'], str(path)))+'\n')
    if execute(run/'build.log', ['isabelle', 'build', '-b', '-j1', *SESSIONS,
                                 '-o', 'quick_and_dirty=false', 'RustLight_TV_Direct'], timeout=2400):
        raise RuntimeError("Session build failed")

    def scan(group):
        i, rows = group
        path = run/f'{i}.tsv'
        path.write_text(''.join(rows))
        return execute(run/f'{i}.log', ['isabelle', 'process', '-l', 'RustLight_TV_Direct',
                                       *SESSIONS, *OPTIONS, '-T', 'TV_Preflight'],
                       cwd=HERE, env=dict(TV_JOBS=str(path), TV_OUT=str(out)), timeout=args.timeout)

    count = min(len(lines), args.jobs)
    with ThreadPoolExecutor(count) as pool:
        codes = list(pool.map(scan, ((i, lines[i::count]) for i in range(count))))
    if any(codes):
        raise RuntimeError(f"Batch process exit codes {codes}")
    results = {}
    for key, r in unique.items():
        table = out/(key+'.tsv')
        if not table.is_file():
            raise RuntimeError("Missing probe " + key)
        rows = [line.split('\t') for line in table.read_text().splitlines()]
        if (len(rows) < 2 or rows[0][0] != 'parse' or rows[1][0] != 'definitions'
                or rows[0][1] not in ('true', 'false')):
            raise ValueError("Malformed probe " + key)
        paths = [p for p in rows[2:] if p[0] == 'path']
        values = ('true', 'false') if rows[0][1] == 'true' else ('na',)
        if ([p[1:3] for p in paths] != [[e['module'], e['name']] for e in r['entries']]
                or any(len(p) != 4 or p[3] not in values for p in paths) or rows[1][1] not in values):
            raise ValueError("Inconsistent paths in " + key)
        results[key] = dict(parse=rows[0][1], definitions=rows[1][1], paths=[p[3] for p in paths],
                            rejected_files=[p[1] for p in rows[2:] if p[0] == 'file' and p[2] == 'false'])
    if selected != list(packages(args)):
        raise ValueError("Corpus changed during preflight")
    write(run/'probes.json', results)
    summary = dict(status='preflight_only', records=len(selected), distinct_probes=len(unique),
                   parsed=sum(v['parse']=='true' for v in results.values()),
                   definitions_ok=sum(v['definitions']=='true' for v in results.values()),
                   candidates=sum(len(r['entries']) for r in selected),
                   found=sum(results[r['probe']]['paths'].count('true') for r in selected),
                   proofs_attempted=0)
    return summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('manifest', type=Path)
    for key in ('dataset','adapter','theory','constant','stage'):
        parser.add_argument('--'+key, action='append')
    parser.add_argument('--jobs', type=int, default=2)
    parser.add_argument('--timeout', type=int, default=1800)
    parser.add_argument('--runs', type=Path, default=WORK/'runs')
    args = parser.parse_args()
    if args.jobs < 1 or args.timeout < 1:
        parser.error('jobs and timeout must be positive')
    args.runs.mkdir(exist_ok=True, parents=True)
    run = Path(tempfile.mkdtemp(prefix='tv-probe.', dir=args.runs.resolve()))
    print(run, flush=True)
    write(run/'invocation.json', dict(argv=sys.argv, cwd=str(Path.cwd()),
                                      theory=sha(HERE/'TV_Preflight.thy'), driver=sha(Path(__file__))))
    try:
        summary = preflight(args, run)
    except (OSError, ValueError, KeyError, RuntimeError) as error:
        summary = dict(status='failed', error=str(error))
    write(run/'summary.json', summary)
    print(json.dumps(summary))
    return int(summary['status'] == 'failed' or summary['definitions_ok'] != summary['distinct_probes']
               or summary['found'] != summary['candidates'])


if __name__ == '__main__':
    sys.exit(main())
