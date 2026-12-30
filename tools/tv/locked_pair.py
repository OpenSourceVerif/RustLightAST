"""Load a pinned, independently built Rust generator for translation experiments."""
import fcntl
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


class LockedPair:
    def __init__(self, work):
        self.guard = work / "scripts/tv-toolchain"
        self.lock = self.snapshot()
        self.gen = work / self.lock["stage1"]["path"]
        self.opt = work / self.lock["stage2"]["path"] / "optimize"
        self.s1env = {}
        self.s2env = {}

    def snapshot(self):
        return json.loads(subprocess.check_output([self.guard, "--json"]))

    def prepare(self, run, cache, cargo, execute, output, sha):
        if self.lock["optimizer_profile"] != "release" or cargo[1] != "+" + self.lock["rust_toolchain"]:
            raise ValueError("Incompatible Rust build configuration")
        home = cache / self.lock["isabelle"]
        self.isabelle = home / "bin/isabelle"
        user = cache / "home"
        user.mkdir(parents=True, exist_ok=True)
        self.s1env = dict(USER_HOME=str(user), ISABELLE=str(self.isabelle))
        with (cache / "setup.lock").open("a") as f:
            fcntl.flock(f, fcntl.LOCK_EX)
            if not home.exists():
                # Patch a new private copy only. No changes to the shared installation.
                original = Path(output("isabelle", "getenv", "-b", "ISABELLE_HOME"))
                helper = self.gen / "test/afp-Isabelle2025/tools"
                with tempfile.TemporaryDirectory(dir=cache) as tmp:
                    copy = Path(tmp) / home.name
                    shutil.copytree(original, copy, symlinks=True)
                    target = copy / "src/Tools/Code/code_target.ML"
                    if not target.resolve().is_relative_to(copy.resolve()):
                        raise ValueError("Code_Target points outside private copy")
                    if execute(run / "interface.log", [sys.executable, "-B", "-c",
                            "import native_patch,sys; print(native_patch.apply(sys.argv[1]))", copy],
                            cwd=helper):
                        raise RuntimeError("Cannot prepare the private Code_Target interface")
                    copy.rename(home)
            if sha(home / "src/Tools/Code/code_target.ML") != self.lock["code_target_sha256"]:
                raise ValueError("Unexpected Stage 1 Code_Target implementation")
            def setting(*args):
                return subprocess.check_output([self.isabelle, *args], env=os.environ | self.s1env,
                                               text=True).strip()
            if setting("version") != self.lock["isabelle"]:
                raise ValueError("Stage 1 Isabelle version drift")
            if execute(run / "generator.log", [self.isabelle, "build", "-b", "-j1", "-d", self.gen,
                       "-o", "threads=8", "-o", "quick_and_dirty=false", "Rust"],
                       env=self.s1env, timeout=2400):
                raise RuntimeError("Stage 1 session build failed")
            heaps, ml = setting("getenv", "-b", "ISABELLE_HEAPS", "ML_IDENTIFIER").splitlines()
            self.heap = Path(heaps) / ml / "Rust"
            if not self.heap.resolve().is_relative_to(user.resolve()):
                raise ValueError("Unexpected Stage 1 heap location")
        # The Stage 2 executable invokes rustfmt through PATH. Preserve its options.
        fmt = Path(output("rustup", cargo[1], "which", "rustfmt"))
        wrapper = run / "bin/rustfmt"
        wrapper.parent.mkdir()
        wrapper.write_text("""#!/usr/bin/env python3
import os, sys
args = sys.argv[1:]
i = args.index('--config') + 1
args[i] += ',' + os.environ['TV_RUSTFMT_OPTION']
fmt = os.environ['TV_REAL_RUSTFMT']
os.execv(fmt, [fmt, *args])
""")
        wrapper.chmod(0o755)
        self.s2env = dict(PATH=str(wrapper.parent) + os.pathsep + os.environ["PATH"],
                          TV_RUSTFMT_OPTION=self.lock["rustfmt"], TV_REAL_RUSTFMT=str(fmt))
        return dict(lock=self.lock, formatter=sha(fmt), wrapper=sha(wrapper), driver=sha(Path(__file__)))

    def validate(self):
        if self.lock != self.snapshot():
            raise ValueError("Translation toolchain changed during the run")
