# Replay existing translations

[batch.py](batch.py) and [TV_Preflight.thy](TV_Preflight.thy) recheck a
saved corpus. To generate fresh translations or run the single-theory
preflight, use the [TV driver](../../tools/tv/). Earlier paths for that
driver and the [cache test](../../tests/tv/test_cache.py) remain available
as symbolic links.

## Recheck built translations

Use `batch.py` from the server workspace to check existing packages against the
current RustLight theories. Supply a trusted JSON Lines inventory. For example,

```sh
python3 -B RustLightAST/experiments/tv/batch.py \
    runs/tv-p1.FeCYQdsN/primary/corpus.jsonl \
    --adapter peano --stage 1 --stage 2 --constant Variables_Test.param_id
```

Each record identifies a source inventory (`source`, `source_sha256`, `entries`)
and a compiled crate (`package`, `sha256`, `lock_sha256`). Paths are relative to
the inventory. The driver verifies the files and reuses identical checks within
the selection. It does not generate, optimize, or rebuild Rust code. Repeat
`--constant`, `--theory`, `--dataset`, `--adapter`, or `--stage` to specify
alternatives. Different filters are combined by intersection. With no filters
all built records are selected, including additional original adapters and
supplementary formatting trials. For the three main configurations use
`--adapter peano --adapter bigint --adapter u128 --stage 1 --stage 2`.

Each invocation writes to a fresh `tv-probe.*` directory below `--runs`.
`selection.json` associates source entries with keys in `probes.json`.
The `found` field counts path hits even when definitions fail. Check all three
fields for static readiness. Exit status is nonzero for an empty selection,
a changed file, a failed process, a rejected package or a missing path.
An entry hit alone establishes neither its HOL correspondence nor a proof.
