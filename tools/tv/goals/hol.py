import json
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from signatures import AST, HERE, require


def collect(inventory, out, session, workers):
    out.mkdir()
    script = out / "Collect.ML"
    script.write_text(
        "local\n"
        + (HERE / "decl.ML").read_text()
        + "\nin\n"
        + (HERE / "hol.ML").read_text()
        + "\nend;\n"
    )
    jobs = []
    for f in sorted((inventory / "primary/manifests").glob("hol*.json")):
        row = json.loads(f.read_text())
        require(
            Path(row["inputs"]).read_bytes()
            == (
                (session / "hol" if (session / "translate").is_dir() else session)
                / "candidates"
                / Path(row["inputs"]).name
            ).read_bytes(),
            f,
        )
        jobs.append([row[k] for k in ["id", "context", "requested_roots", "package"]])

    def run(i):
        d = out / str(i)
        d.mkdir()
        batch = jobs[i::workers]
        (d / "jobs.tsv").write_text("".join("\t".join(r) + "\n" for r in batch))
        expr = 'Context.setmp_generic_context (SOME (Context.Theory (Thy_Info.get_theory "P1Hol.P1Base"))) (ML_Context.eval_file ML_Compiler.flags) (Path.explode (getenv "P4_ML"))'
        with (d / "log").open("w") as log:
            subprocess.run(
                [
                    "isabelle",
                    "process",
                    *(
                        ["-d", session, "-d", session / "hol"]
                        if (session / "translate").is_dir()
                        else [
                            "-d",
                            AST.parent / "Isabelle2Rust",
                            "-d",
                            AST / "theories",
                            "-d",
                            session,
                        ]
                    ),
                    "-l",
                    "P1Hol",
                    "-o",
                    "threads=2",
                    "-o",
                    "quick_and_dirty=false",
                    "-e",
                    expr,
                ],
                stdout=log,
                stderr=subprocess.STDOUT,
                env=dict(
                    os.environ,
                    USER_HOME=str(session / "home"),
                    P4_ML=str(script),
                    P4_WORK=str(d),
                    P4_NAMES=str(d / "trace") if (session / "translate").is_dir() else "",
                ),
                check=True,
                timeout=1800,
            )
        for k, _, roots, _ in batch:
            f = d / (k + ".tsv")
            require(
                [s.split("\t")[1] for s in f.read_text().splitlines()]
                == Path(roots).read_text().splitlines(),
                k,
            )
        print("MATCH", i, len(batch), flush=True)

    with ThreadPoolExecutor(max_workers=workers) as pool:
        list(pool.map(run, range(workers)))
    print("Batches", len(jobs))


if __name__ == "__main__":
    collect(*(Path(s).resolve() for s in sys.argv[1:4]), int(sys.argv[4]))
