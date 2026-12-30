#!/usr/bin/env python3
"""Generate or reuse paired translations and run the RustLight preflight."""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
AST = HERE.parents[1]
WORK = AST.parent
GEN = WORK / "Isabelle2Rust"
OPT = WORK / "branches/stage2/Isabelle2Rust/optimize"
CARGO = ["cargo", "+1.94.0"]
SESSIONS = ["-d", GEN, "-d", AST / "theories"]
OPTIONS = ["-o", "quick_and_dirty=false", "-o", "parallel_proofs=0", "-o", "threads=2"]
COLLECT = ('Context.setmp_generic_context (SOME (Context.Theory '
           '(Thy_Info.get_theory "Rust.Rust_Base_Setup"))) '
           '(ML_Context.eval_file ML_Compiler.flags) (Path.explode (getenv "TV_COLLECT"))')


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def identity(data):
    return hashlib.sha256(json.dumps(data, sort_keys=True).encode()).hexdigest()


def tree(path):
    return {str(p.relative_to(path)): sha(p) for p in sorted(path.rglob("*")) if p.is_file()}


def write(path, data):
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2, sort_keys=True) + "\n")


def output(*cmd):
    return subprocess.check_output(cmd, text=True).strip()


def execute(log, args, *, cwd=WORK, env=None, timeout=600):
    start = time.monotonic()
    cmd = list(map(str, args))
    with log.open("w") as stream:
        # timeout also terminates the subprocess group of Isabelle or Cargo.
        status = subprocess.run(["timeout", "-k", "10", str(timeout), *cmd],
                                cwd=cwd, env=os.environ | (env or {}),
                                stdout=stream, stderr=subprocess.STDOUT).returncode
    record = dict(argv=cmd, cwd=str(cwd), env=env or {}, exit=status,
                  timeout=timeout, seconds=round(time.monotonic() - start, 3))
    write(log.with_suffix(".json"), record)
    return status


def fresh(record):
    return all(Path(p).is_file() and sha(Path(p)) == digest
               for p, digest in record["dependencies"].items())


def reuse(index, key, target):
    """Only trust a receipt from this pipeline. Recheck inputs and every emitted byte."""
    if not index.is_file():
        return "missing"
    try:
        info = json.loads(index.read_text())
        origin = Path(info["origin"])
        if info["key"] != key or info["reusable"] is not True or not fresh(info):
            return "inputs_changed"
        if not origin.is_absolute() or not info["files"] or tree(origin) != info["files"]:
            return "artifact_changed"
        if target.name == "stage1":
            deps, allowed = dependencies(origin)
            if not allowed or deps != info["dependencies"]:
                return "inputs_changed"
        shutil.copytree(origin, target)
        if tree(target) != info["files"]:
            raise ValueError("copy mismatch")
        return "hit"
    except (ValueError, KeyError, TypeError, AttributeError, OSError):
        if target.exists():
            shutil.rmtree(target)
        return "invalid"


def publish(index, receipt):
    # Each run keeps its own immutable copy. Publish only a pointer and digests.
    with tempfile.NamedTemporaryFile(dir=index.parent, delete=False, mode="w") as f:
        json.dump(receipt, f)
    os.replace(f.name, index)


def receipt(target, key, reason, deps=None, reusable=True):
    return dict(key=key, cache=reason, origin=str(target), files=tree(target),
                dependencies=deps or {}, reusable=reusable)


def prepare(run, cache, pair=None, translations_only=False):
    checker_build = ["isabelle", "build", "-b", "-j1", *SESSIONS,
                     "-o", "quick_and_dirty=false", "RustLight_TV_Direct"]
    if not translations_only and execute(run / "sessions.log", checker_build, timeout=2400):
        raise RuntimeError("Isabelle build failed, see sessions.log")
    if not translations_only:
        heaps, ml = output("isabelle", "getenv", "-b", "ISABELLE_HEAPS", "ML_IDENTIFIER").splitlines()
        heaps = Path(heaps) / ml
    gen, opt = (pair.gen, pair.opt) if pair else (GEN, OPT)
    config = pair.prepare(run, cache, CARGO, execute, output, sha) if pair else None
    target = cache / "optimizer"
    if execute(run / "optimizer.log", [*CARGO, "build", "--offline", "--locked",
                                       *(["--release"] if pair else []),
                                       "--bin", "cargo-opt", "--target-dir", target], cwd=opt):
        raise RuntimeError("Optimizer build failed, see optimizer.log")
    optimizer = target / ("release" if pair else "debug") / "cargo-opt"
    tools = dict(isabelle=output("isabelle", "version"), rustc=output("rustc", "+1.94.0", "-vV"),
                 cargo=output(*CARGO, "-V"), generator=sha(pair.heap if pair else heaps / "Rust"),
                 collector=sha(HERE / "Export.ML"), optimizer=sha(optimizer),
                 checker=sha(HERE / "Check.thy"), driver=sha(Path(__file__)),
                 heaps={} if translations_only else {p.name: sha(p) for p in heaps.glob("RustLight*")
                        if p.name in ("RustLight_Syntax", "RustLight_Semantics", "RustLight_TV",
                                      "RustLight_TV_Rel", "RustLight_TV_Direct")})
    if pair:
        tools["paired"] = config
    tools["repositories"] = {str(p.relative_to(WORK)): {
        "head": output("git", "-C", p, "rev-parse", "HEAD"),
        "status": output("git", "-C", p, "status", "--porcelain")}
        for p in (gen, opt.parent, opt.parents[1] / "RustLightAST", AST)}
    write(run / "tools.json", tools)
    return tools, optimizer


def dependencies(target):
    deps = {}
    reusable = True
    for line in (target / "dependencies.tsv").read_text().splitlines():
        file, extra = line.split("\t")
        path = Path(file).resolve()
        deps[str(path)] = sha(path)
        # A theory using e.g. ML_file needs auxiliary file tracking before reuse.
        reusable &= extra == "false"
    return deps, reusable


def stage1(source, run, cache, tools, previous, pair=None):
    start = time.monotonic()
    inputs = {k: tools[k] for k in ("isabelle", "rustc", "cargo", "collector", "generator")}
    if pair:
        inputs["stage1"] = pair.lock["stage1"]
    key = identity([str(source), sha(source), inputs])
    target = run / "stage1"
    index = cache / ("s1-" + key + ".json")
    reason = reuse(previous / "stage1.json" if previous else index, key, target)
    if reason != "hit":
        target.mkdir()
        env = dict(TV_OUT=str(target), TV_THEORY=str(source.with_suffix("")),
                   TV_COLLECT=str(HERE / "Export.ML"))
        if pair:
            env.update(pair.s1env)
        sessions = ["-d", pair.gen] if pair else SESSIONS
        isabelle = pair.isabelle if pair else "isabelle"
        if execute(run / "export.log", [isabelle, "process", "-l", "Rust", *sessions,
                                       *OPTIONS, "-e", COLLECT], env=env):
            raise RuntimeError("Stage 1 failed, see export.log")
    if not (target / "entries.tsv").exists():
        raise RuntimeError("No named Rust export found")
    deps, reusable = dependencies(target)
    for i, path in enumerate(map(Path, deps), 1):
        dest = run / "sources" / str(i) / path.name
        dest.parent.mkdir(parents=True)
        shutil.copyfile(path, dest)
        if sha(dest) != deps[str(path)]:
            raise ValueError("Source changed during capture")
    if str(source) not in deps or key != identity([str(source), sha(source), inputs]):
        raise RuntimeError("Source changed during export or was not loaded")
    info = receipt(target, key, reason, deps, reusable)
    info["seconds"] = round(time.monotonic() - start, 3)
    write(run / "stage1.json", info)
    if reusable:
        publish(index, info)
    return info


def inventory(run, source, info):
    groups = defaultdict(list)
    for line in (run / "stage1/entries.tsv").read_text().splitlines():
        command, lineno, prefix, module, constant, ty, generic = line.split("\t")
        package = Path(prefix)
        if package.is_absolute() or ".." in package.parts or package.parts[0] != "code":
            raise ValueError("Invalid package prefix")
        if not (run / "stage1" / package / "Cargo.toml").is_file():
            raise ValueError("Missing package " + prefix)
        # A path hypothesis only. The serializer can rename or move a declaration.
        parts = constant.split(".")
        candidate = [module or parts[0], parts[-1]]
        groups[prefix].append(dict(source=str(source), source_sha256=info["dependencies"][str(source)],
                                   command=int(command), line=int(lineno), prefix=prefix,
                                   module=module, constant=constant, type_sha1=ty,
                                   generic=generic == "true", candidate=candidate))
    if not groups:
        raise ValueError("Empty export inventory")
    return groups


def stage2(run, cache, previous, prefix, s1, optimizer, flags, pair=None, config=None):
    start = time.monotonic()
    source = run / "stage1" / prefix
    root = run / "stage2" / prefix
    root.mkdir(parents=True)
    target = root / "pkg"
    key = identity([s1["key"], s1["dependencies"], prefix, tree(source), sha(optimizer), flags, config])
    index = cache / ("s2-" + key + ".json")
    prior = previous / "stage2" / prefix / "receipt.json" if previous else index
    reason = reuse(prior, key, target) if s1["cache"] == "hit" else "upstream_rebuilt"
    if reason != "hit":
        rc = execute(root / "opt.log", [optimizer, source, *flags, "--out-dir", target],
                     env=pair.s2env if pair else None,
                     timeout=pair.lock["optimizer_timeout_seconds"] if pair else 600)
        if rc or not (target / "Cargo.toml").is_file():
            return None
    info = receipt(target, key, reason)
    info.update(flags=flags, seconds=round(time.monotonic() - start, 3))
    write(root / "receipt.json", info)
    publish(index, info)
    return info


def check_package(run, cache, prefix, stage, entries, translation, pair=None, translations_only=False):
    folder = run / "checks" / prefix / str(stage)
    folder.mkdir(parents=True)
    package = folder / "pkg"
    base = dict(static="not_run", compilation="not_run", check_dir=str(folder.relative_to(run)))
    if not translation:
        return base | dict(reason="optimizer_failed")
    src = Path(translation["origin"])
    if stage == 1:
        src /= prefix
    shutil.copytree(src, package)
    digest = identity(tree(package))
    base.update(package_sha256=digest, cache=translation["cache"])
    gen = pair.gen if pair else GEN
    lock = gen / "scripts/isabelle-exported.Cargo.lock"
    if execute(folder / "lock.log", [sys.executable, gen / "scripts/ensure-cargo-lock.py",
                                     package / "Cargo.toml", lock],
               env={"CARGO_NET_OFFLINE": "true", "CARGO": " ".join(CARGO)}):
        return base | dict(reason="lock_unavailable")
    base["lock_sha256"] = sha(package / "Cargo.lock")
    build = [*CARGO, "build", "--offline", "--locked", "--lib", "--target-dir",
             cache / "build" / digest, "--manifest-path", package / "Cargo.toml"]
    if execute(folder / "build.log", build, timeout=pair.lock["cargo_build_timeout_seconds"] if pair else 600):
        return base | dict(compilation="failed", reason="build_failed")
    base.update(compilation="built")
    if tree(src / "src") != tree(package / "src") or sha(src / "Cargo.toml") != sha(package / "Cargo.toml"):
        raise RuntimeError("Build changed the inputs")
    if translations_only:
        return base | dict(reason="compiled")
    rows = ["\t".join(e["candidate"]) for e in entries]
    (folder / "entries.tsv").write_text("".join(r + "\n" for r in rows))
    shutil.copyfile(HERE / "Check.thy", folder / "Check.thy")
    log = folder / "check.log"
    rc = execute(log, ["isabelle", "process", "-l", "RustLight_TV_Direct",
                       *SESSIONS, *OPTIONS, "-T", "Check"], cwd=folder)
    if rc:
        reason = "static_timeout" if rc == 124 else "static_check_failed"
        if "*** RustLight could not parse " in log.read_text(errors="replace"):
            reason = "rustlight_parse_failed"
        return base | dict(static="failed", reason=reason)
    findings = (folder / "static.tsv").read_text().splitlines()
    if len(rows) != len(findings) or any(f not in (r + "\ttrue", r + "\tfalse")
                                         for r, f in zip(rows, findings)):
        raise ValueError("Invalid static results")
    return base | dict(static="checked", paths=[f.endswith("\ttrue") for f in findings])


def run_checks(args, run):
    cache = args.cache.resolve()
    cache.mkdir(parents=True, exist_ok=True)
    source = args.source.resolve(strict=True)
    if source.suffix != ".thy":
        raise ValueError("Expected a .thy file")
    previous = args.from_run.resolve(strict=True) if args.from_run else None
    pair = None
    if args.translations_only or args.locked_pair or source.is_relative_to(WORK / "branches/stage1/Isabelle2Rust"):
        from locked_pair import LockedPair
        pair = LockedPair(WORK)
        cache = cache / "locked"
        cache.mkdir(exist_ok=True)
        print(f"TV workspace lock: Stage 1 {pair.gen}@{pair.lock['stage1']['commit'][:12]}, "
              f"Stage 2 {pair.opt.parent}@{pair.lock['stage2']['commit'][:12]} (release)",
              file=sys.stderr, flush=True)
    else:
        print(f"TV adjacent generator: Stage 1 {GEN}, Stage 2 {OPT.parent} (debug, no pair lock)",
              file=sys.stderr, flush=True)
    tools, optimizer = prepare(run, cache, pair, args.translations_only)
    s1 = stage1(source, run, cache, tools, previous, pair)
    groups = inventory(run, source, s1)
    flags = [*(pair.lock["optimizer_flags"] if pair else ["--hol-values"]), *args.opt_flag]
    tasks = []
    jobs = []
    for prefix, entries in groups.items():
        for stage in (1, 2):
            jobs.append((prefix, stage, entries))
            for e in entries:
                task_id = identity([s1["key"], s1["dependencies"], prefix, e["command"],
                                    e["constant"], stage, [] if stage == 1 else [tools["optimizer"], flags, tools.get("paired")]])
                tasks.append(e | dict(id=task_id, stage=stage, R="not_run", T="not_run", S="not_run"))
    if len({t["id"] for t in tasks}) != len(tasks):
        raise ValueError("Duplicate task IDs")
    write(run / "tasks.json", tasks)
    print(f"Stage 1 {s1['cache']}, {len(groups)} exports, {len(tasks)} raw stage tasks", flush=True)

    def work(job):
        prefix, stage, entries = job
        translation = s1 if stage == 1 else stage2(
            run, cache, previous, prefix, s1, optimizer, flags, pair, tools.get("paired"))
        return check_package(run, cache, prefix, stage, entries, translation, pair, args.translations_only)

    results = []
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for job, result in zip(jobs, pool.map(work, jobs)):
            prefix, stage, entries = job
            paths = result.pop("paths", [None] * len(entries))
            print(prefix, stage, result.get("cache", "-"), result["compilation"], result["static"],
                  "paths=not_run" if args.translations_only else f"paths={paths.count(True)}/{len(entries)}",
                  flush=True)
            for path in paths:
                task = tasks[len(results)]
                if (task["prefix"], task["stage"]) != (prefix, stage):
                    raise ValueError("Out-of-order package result")
                reason = result.get("reason") or ("proof_pending" if path else "path_unresolved")
                results.append(task | result | dict(path_found=path, reason=reason))
    for prefix in groups:
        folder = run / "stage2" / prefix
        if (folder / "receipt.json").is_file():
            s2 = json.loads((folder / "receipt.json").read_text())
            if tree(folder / "pkg") != s2["files"]:
                raise ValueError("Stage 2 changed during validation")
    if not fresh(s1) or tree(run / "stage1") != s1["files"]:
        raise ValueError("Stage 1 or its dependencies changed during validation")
    if len(tasks) != len(results):
        raise ValueError("Incomplete results")
    if pair:
        pair.validate()
    write(run / "results.json", results)
    return dict(exports=len(groups), tasks=len(tasks), built=sum(t["compilation"] == "built" for t in results),
                static_checked=sum(t["static"] == "checked" for t in results),
                reasons=dict(Counter(t["reason"] for t in results)),
                paths_found=None if args.translations_only else sum(t["path_found"] is True for t in results),
                proofs_attempted=0,
                status="translations_only" if args.translations_only else "preflight_only")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--runs", type=Path, default=WORK / "runs")
    parser.add_argument("--cache", type=Path, default=WORK / "cache/tv")
    parser.add_argument("--from-run", type=Path, help="reuse verified translations from one prior run")
    parser.add_argument("--opt-flag", action="append", default=[],
                        choices=["--keep-unused-copy", "--disable-borrow", "--disable-copy"])
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--locked-pair", action="store_true", help="use the workspace-pinned Stage 1 and Stage 2")
    parser.add_argument("--translations-only", action="store_true", help="build both pinned translations and stop before static checks")
    parser.add_argument("--preflight", action="store_true", help="require only the static checks")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if args.translations_only and args.preflight:
        parser.error("choose one check level")
    args.runs.mkdir(parents=True, exist_ok=True)
    run = Path(tempfile.mkdtemp(prefix="tv-verify.", dir=args.runs.resolve()))
    print(run, flush=True)
    os.environ.pop("RUSTC_BOOTSTRAP", None)
    os.environ["RUST_MIN_STACK"] = "67108864"
    os.environ["ISABELLE_CARGO"] = shutil.which("cargo") or "cargo"
    write(run / "invocation.json", dict(argv=sys.argv, cwd=str(Path.cwd()), user_home=os.getenv("USER_HOME")))
    try:
        summary = run_checks(args, run)
    except (OSError, KeyError, ValueError, RuntimeError, subprocess.CalledProcessError) as error:
        summary = dict(status="failed", error=str(error))
    write(run / "summary.json", summary)
    print(json.dumps(summary))
    if summary["status"] == "translations_only":
        return int(summary["built"] != summary["tasks"])
    if summary["status"] == "failed" or summary["paths_found"] != summary["tasks"]:
        return 1
    # Fail closed until all three original obligations have an audited checker.
    return 0 if args.preflight else 2


if __name__ == "__main__":
    sys.exit(main())
