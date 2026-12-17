"""Cross the signed i8 extremes, signs and zero for non-constant expressions."""


def signed_boundaries():
    values = [-128, -127, -1, 0, 1, 7, 127]
    ops = {"add": "+", "mul": "*", "div": "/", "rem": "%", "shr": ">>"}
    source = []
    for name, op in ops.items():
        source.append(f"fn {name}(a:i8,b:i8)->i8 {{ a {op} b }}")
        for i, a in enumerate(values):
            for j, b in enumerate(values):
                source.append(
                    f"pub fn case_{name}_{i}_{j}()->i8 {{ {name}({a}i8,{b}i8) }}"
                )
    return "\n".join(source) + "\n"
