#!/usr/bin/env python3
"""Run the full frontend export from the canonical RustLight theories through Stage-2."""

from pathlib import Path
import os
import sys

if __name__ == "__main__":
    runner = Path(__file__).resolve().parents[1] / "experiments/check_new_frontend.py"
    os.execv(sys.executable, [sys.executable, str(runner), "--stage2", *sys.argv[1:]])
