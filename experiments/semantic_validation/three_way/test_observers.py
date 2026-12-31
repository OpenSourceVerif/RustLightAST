"""Check the finite observers against independently computed test vectors.

These expected payloads are test controls only. They never replace any of
the three measured results and do not enter the differential pass counts.
"""

from itertools import product
from pathlib import Path
from report import keyed, require


def pack(radix, digits):
    result = 1
    for x in digits:
        require(0 <= x < radix, x)
        result = result * radix + x
    return result


def swap(p):
    return 2 * (p % 2) + p // 2


def tree_samples():
    leaves = [(p,) for p in range(4)]
    nodes = [(p, lhs, rhs) for lhs, p, rhs in product(leaves, range(4), leaves)]
    trees = leaves + nodes + [(2, nodes[-2], leaves[1]), (2, leaves[1], nodes[-2])]

    def prefix(node, flip, mirror):
        p = swap(node[0]) if flip else node[0]
        if len(node) == 1:
            return [p]
        a, b = node[1:]
        if mirror:
            a, b = b, a
        return [4 + p] + prefix(a, flip, mirror) + prefix(b, flip, mirror)

    for t in trees:
        for op, flip, mirror in [
            ("ftree_flip", 1, 0),
            ("ftree_mirror", 0, 1),
            ("ftree_transform_chain", 1, 1),
        ]:
            yield op, pack(8, prefix(t, flip, mirror))


def list_samples():
    for size in range(3):
        for xs in product(range(4), repeat=size):
            yield "olist_swap_bits", pack(4, map(swap, xs))
            yield "olist_reverse", pack(4, reversed(xs))
            yes = pack(4, (x for x in xs if x != 0))
            no = pack(4, (x for x in xs if x == 0))
            require(yes < 32 and no < 32, (yes, no))
            yield "olist_partition", 32 * yes + no


def nested_samples():
    for i in range(8):
        # Flipping each leaf complements its three bits. Mirror also swaps
        # children under And and If, retaining the condition.
        a, b = 7 - i, i
        cases = [([a], [a]), ([8, a], [8, a]), ([9, a, b], [9, b, a])]
        cases.extend(([c, 8, a, 9, a, b], [c, 9, b, a, 8, a]) for c in (10, 11))
        for first, second in cases:
            yield "expr_flip_tags", pack(16, first)
            yield "expr_transform_chain", pack(16, second)


def function_samples():
    functions = list(product((False, True), repeat=2))
    for f, x in product(functions, (False, True)):
        yield "apply_twice", f[f[x]]
        for g in functions:
            yield "compose", f[g[x]]
            for choose in (False, True):
                yield "choose_fun", (f if choose else g)[x]


def check():
    root = Path("structure")
    cases = keyed(root / "cases.tsv", 8, True)
    native = keyed(root / "native.tsv", 3)
    samples = {
        "IntegratedTree": tree_samples,
        "IntegratedList": list_samples,
        "IntegratedNestedData": nested_samples,
        "HigherOrder": function_samples,
    }
    seen = set()
    for stage in ("stage1", "stage2"):
        for module, make in samples.items():
            vectors = list(make())
            for i, (op, value) in enumerate(vectors):
                key = (
                    f"unit_{module}_Test_export1_{stage}_{i // 24 * 24:03}",
                    f"value_{i:03}_{op}",
                )
                expected = (
                    "bool " + str(value).lower()
                    if isinstance(value, bool)
                    else "u64 " + str(value)
                )
                require(
                    cases[key][3] == op and native[key] == [expected],
                    (key, expected, native[key]),
                )
                seen.add(key)
    require(seen == native.keys() == cases.keys(), "unexpected observer rows")
    print("Checked finite observer vectors:", len(seen))


if __name__ == "__main__":
    check()
