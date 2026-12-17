#!/usr/bin/env python3
"""Round-trip generated Rust with the exported RustLight frontend."""

import argparse
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import tempfile


REPO = Path(__file__).resolve().parents[1]
BACKEND = REPO.parent / "Isabelle2Rust"
FIXTURES = REPO.parent / "RustLightOA/tests/fixtures"
DRIVER = REPO / "experiments/frontend_driver"
STACK = BACKEND / "scripts/with-stack.sh"
CARGO = shlex.split(os.environ.get("CARGO", "cargo +1.94.0"))


def run(args, env, **kwargs):
    return subprocess.run(args, env=env, check=True, timeout=900, **kwargs)


def roundtrip(source, target, binaries, env):
    target.mkdir(parents=True)
    for name in ("Cargo.toml", "Cargo.lock", "build.rs"):
        if (source / name).is_file():
            shutil.copy2(source / name, target)
    files = sorted((source / "src").rglob("*.rs"))
    if not files:
        raise ValueError(f"No Rust modules in {source}")
    for path in files:
        relative = path.relative_to(source)
        output = target / relative
        output.parent.mkdir(parents=True, exist_ok=True)
        rewritten = None
        for binary in binaries:
            command = ["sh", STACK, "65536", binary]
            printed = run([*command, path], env, stdout=subprocess.PIPE).stdout
            if rewritten is None:
                rewritten = printed
                output.write_bytes(rewritten)
            elif printed != rewritten:
                raise ValueError(f"Stage-2 changed the printer output for {path}")
            again = run([*command, output], env, stdout=subprocess.PIPE).stdout
            if again != rewritten:
                raise ValueError(f"Printing was not idempotent for {path} with {binary}")
    run([*CARGO, "check", "--offline", "--manifest-path", target / "Cargo.toml"], env)
    return len(files)


def build_driver(project, target_dir, env):
    run(
        [*CARGO, "test", "--locked", "--release", "--manifest-path", project / "Cargo.toml"],
        dict(env, CARGO_TARGET_DIR=str(target_dir)),
    )
    return target_dir / "release/rustlight-frontend"


def optimize_frontend(work, target_dir, env):
    export = REPO / "theories/frontend/generated/split/export1"
    stage2 = work / "stage2"
    log = target_dir / "stage2.log"
    optimizer = BACKEND / "optimize/Cargo.toml"
    with log.open("wb") as stream:
        run(
            ["sh", STACK, "65536", *CARGO, "run", "--quiet", "--locked", "--release",
             "--manifest-path", optimizer, "--bin", "cargo-opt", "--", export, "--out-dir", stage2, "--analysis-report", work / "analysis.json"],
            dict(env, CARGO_TARGET_DIR=str(optimizer.parent / "target")),
            stdout=stream,
            stderr=subprocess.STDOUT,
        )
    rows = {row["path"]: row for row in json.loads((work / "analysis.json").read_text())["files"]}
    for source in sorted((export / "src").rglob("*.rs")):
        path = source.relative_to(export).as_posix()
        row = rows[path]
        if source.read_bytes().startswith(b"// @isabelle2rust:raw_code_module"):
            if (stage2 / path).read_bytes() != source.read_bytes():
                raise ValueError(f"Stage-2 changed raw module {path}")
        elif row["parsed_fragments"] == 0:
            raise ValueError(f"Stage-2 did not process any items in {path}. See {log}")
    print(f"Self-host input: {len(rows)} files, "
          f"{sum(row['parsed_fragments'] for row in rows.values())} parsed fragments, "
          f"{sum(row['original_fragments'] for row in rows.values())} verbatim fragments.", flush=True)

    driver = work / "driver"
    driver.mkdir()
    for directory in ("src", "tests"):
        shutil.copytree(DRIVER / directory, driver / directory)
    shutil.copy2(DRIVER / "Cargo.lock", driver)
    manifest = (DRIVER / "Cargo.toml").read_text()
    (driver / "Cargo.toml").write_text(
        manifest.replace("../../theories/frontend/generated/split/export1", "../stage2")
    )
    print(f"Stage-2 optimizer log: {log}", flush=True)
    return build_driver(driver, target_dir / "stage2", env)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--skip-export", action="store_true", help="reuse the generated frontend crate")
    parser.add_argument("--stage2", action="store_true", help="compare with the existing Stage-2 optimizer")
    parser.add_argument("--package", action="append", type=Path, default=[], help="check an extra Rust crate")
    args = parser.parse_args()
    env = dict(os.environ, CARGO=shlex.join(CARGO))
    env.pop("RUSTC_BOOTSTRAP", None)
    env.setdefault("AFP_RUST_QUIET", "1")
    env.setdefault("RUSTFLAGS", "-Awarnings")
    if not args.skip_export:
        run(
            [
                env.get("ISABELLE", "isabelle"), "build", "-e",
                "-d", BACKEND, "-d", REPO / "theories", "RustLight_Frontend_Split",
            ],
            env,
        )

    target_dir = DRIVER / "target"
    env["CARGO_TARGET_DIR"] = str(target_dir)
    binary = build_driver(DRIVER, target_dir, env)

    unit_packages = []
    for group, name in (("functions", "InfixPrecedence_Test"), ("types", "Tuple_Test")):
        unit_dir = BACKEND / "test/unit" / group
        package = unit_dir / "stage1" / name / "export1"
        if not (package / "Cargo.toml").is_file():
            run(
                ["make", "-C", BACKEND, "gen", f"DIR={unit_dir.relative_to(BACKEND)}", f"Name={name}"],
                env,
            )
        unit_packages.append((name, package))

    corpus = [
        ("bench_l0", REPO / "theories/elab/fixtures/bench_l0"),
        *((name, FIXTURES / name) for name in ("integrated_tree", "last_use", "borrow_calls", "mut_chains")),
        *unit_packages,
        *((path.name, path.resolve()) for path in args.package),
    ]
    total = 0
    with tempfile.TemporaryDirectory() as workdir:
        work = Path(workdir)
        binaries = [binary]
        if args.stage2:
            binaries.append(optimize_frontend(work, target_dir, env))
        for index, (name, package) in enumerate(corpus):
            files = roundtrip(package, work / str(index), binaries, env)
            total += files
            print(f"{name}: {files} files round-tripped and compiled", flush=True)
    print(f"Round-tripped {total} files in {len(corpus)} packages.")
    if args.stage2:
        print("Stage-1 and Stage-2 produced byte-identical output for every file.")


if __name__ == "__main__":
    main()
