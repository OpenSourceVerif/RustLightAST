#!/usr/bin/env python3
"""Test the syntax-only RustLight export before and after Stage 2."""

import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile


EXPERIMENT = Path(__file__).resolve().parent
REPO = EXPERIMENT.parents[1]
BACKEND = REPO.parent / "Isabelle2Rust"
TARGET = EXPERIMENT / "target"
CARGO = shlex.split(os.environ.get("CARGO", "cargo +1.94.0"))


def run(args, env, **kwargs):
    return subprocess.run(args, env=env, check=True, **kwargs)


def test_package(package, env):
    manifest = package / "Cargo.toml"
    run(
        [
            sys.executable,
            BACKEND / "scripts/ensure-cargo-lock.py",
            manifest,
            BACKEND / "scripts/isabelle-exported.Cargo.lock",
        ],
        env,
    )
    run([*CARGO, "test", "--locked", "--target-dir", package / "target",
         "--manifest-path", manifest], env)


def main():
    env = dict(os.environ, CARGO=shlex.join(CARGO))
    env.pop("RUSTC_BOOTSTRAP", None)
    env.setdefault("AFP_RUST_QUIET", "1")
    env.setdefault("RUSTFLAGS", "-Awarnings")
    run(
        [
            os.environ.get("ISABELLE", "isabelle"), "build", "-e",
            "-d", BACKEND, "-d", REPO / "theories", "-d", EXPERIMENT,
            "RustLight_Stage2_Experiment",
        ],
        env,
    )

    stage1 = TARGET / "stage1/export1"
    test_package(stage1, env)

    with tempfile.TemporaryDirectory(dir=TARGET) as work:
        stage2 = Path(work) / "stage2"
        log = TARGET / "stage2.log"
        try:
            with log.open("w") as stream:
                run(
                    [
                        "sh", BACKEND / "scripts/with-stack.sh", "65536",
                        *CARGO, "run", "--quiet", "--locked", "--release",
                        "--manifest-path", BACKEND / "optimize/Cargo.toml",
                        "--bin", "cargo-opt", "--", stage1, "--out-dir", stage2,
                    ],
                    env,
                    stdout=stream,
                    stderr=subprocess.STDOUT,
                )
        finally:
            print(log.read_text(), end="", flush=True)
        test_package(stage2, env)

        # The optimizer's progress messages vary between backend versions.
        source = (stage1 / "src/RustLight.rs").read_bytes()
        rewritten = (stage2 / "src/RustLight.rs").read_bytes()
        if b"// @isabelle2rust:compound_where" in source:
            raise SystemExit("Unexpected compound_where marker in the syntax export.")
        if rewritten == source:
            raise SystemExit(f"Stage-2 passed RustLight.rs through without rewriting it. See {log}.")

        destination = TARGET / "stage2"
        if destination.exists():
            shutil.rmtree(destination)
        stage2.rename(destination)

    for name, package in (("Stage-1", stage1), ("Stage-2", destination)):
        source = package / "src/RustLight.rs"
        print(f"{name} {source}: {source.read_text().count('.clone()')} explicit clone calls")


if __name__ == "__main__":
    main()
