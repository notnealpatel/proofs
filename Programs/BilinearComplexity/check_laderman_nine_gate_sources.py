#!/usr/bin/env python3
"""Exact source-fidelity audit for the issue-15 Lean scaffold (Python stdlib only).

Run from any directory. Optionally pass a local copy of the pinned JSON to
avoid network access. This checks data, NOT the open complex border-rank bound.
No Sage execution or floating-point arithmetic is used: only literal integer
matrix rows are parsed from the Sage source.
"""

import argparse
import ast
import hashlib
import itertools
import json
from pathlib import Path
import re
import urllib.request


REVISION = "087278e449d4858362ef27e4989287e521713dfd"
URL = (
    "https://raw.githubusercontent.com/thatnealpatel/proofs/"
    + REVISION + "/cmd/visualize/static/laderman.json"
)
JSON_SHA256 = "36cde43a20f470d58d85d6fc2745c67f1d2b50e967c73f7d298d5039e016f1de"
GATES = [1, 6, 7, 8, 9, 11, 12, 13, 15]  # Historical one-based issue selector.
ROOT = Path(__file__).resolve().parents[2]
SAGE = ROOT / "Programs/BilinearComplexity/laderman_matrices.sage"
LEAN = ROOT / "Proofs/Sorry/BilinearComplexity/LadermanNineGate.lean"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def extract(pattern, text):
    matches = re.findall(pattern, text, flags=re.MULTILINE | re.DOTALL)
    require(len(matches) == 1, "Expected exactly one literal table/selector")
    return matches[0]


def sage_tables(text):
    tables = []
    for name in ("U", "V", "W"):
        literal, suffix = extract(
            r"^" + name + r" = Matrix\(ZZ, (\[.*?\])\)([^\n]*)$", text
        )
        require(suffix == (".transpose()" if name in ("U", "V") else ""),
                "Unexpected source matrix transpose convention")
        m = ast.literal_eval(literal)
        expected = (9, 23) if name == "W" else (23, 9)
        require((len(m), len(m[0])) == expected, "Unexpected Sage matrix shape")
        require(all(len(row) == expected[1] for row in m), "Ragged Sage matrix")
        require(all(type(v) is int for row in m for v in row), "Noninteger data")
        # U/V source literals are already gate-first before .transpose().
        # W is output-first: transpose to gate-first, NOT a matrix-entry transpose.
        tables.append(list(map(list, zip(*m))) if name == "W" else m)
    return tables


def lean_tables(text):
    tables = []
    for name in ("sourceA", "sourceB", "sourceC"):
        literal = extract(
            r"^def " + name + r" : Fin 23 → Fin 9 → ℤ :=\s*(!\[.*?\])\n\n", text
        )
        tables.append(ast.literal_eval(literal.replace("![", "[")))
    selector = ast.literal_eval(extract(
        r"^def residualGates : Fin 9 → Fin 23 := (!\[[^\n]+\])", text
    ).replace("![", "["))
    require(selector == [g - 1 for g in GATES], "Lean issue-15 selector mismatch")
    return tables


def expanded_term(tables, gate):
    a, b, c = [t[gate] for t in tables]
    return [[i, j, l, a[i] * b[j] * c[l]]
            for i, j, l in itertools.product(range(9), repeat=3)
            if a[i] * b[j] * c[l] != 0]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("json_path", nargs="?", type=Path,
                        help="offline copy of the pinned historical JSON")
    args = parser.parse_args()
    if args.json_path is None:
        with urllib.request.urlopen(URL, timeout=60) as response:
            raw = response.read()
    else:
        raw = args.json_path.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == JSON_SHA256,
            "Historical JSON hash mismatch; refusing unpinned data")
    historical = json.loads(raw)
    source = sage_tables(SAGE.read_text())
    require(lean_tables(LEAN.read_text()) == source,
            "Lean integer tables differ from the actual Sage factors")
    factors = [[[int(v) for v in row] for row in historical["factors"][name]]
               for name in ("A", "B", "C")]
    require(all(len(t) == 23 and all(len(row) == 9 for row in t) for t in factors),
            "Unexpected historical factor dimensions")
    mapping = []
    for g in range(23):
        # Search every historical gate by the ordered factor triple, not label.
        matches = [h for h in range(23)
                   if all(source[t][g] == factors[t][h] for t in range(3))]
        require(len(matches) == 1, f"No unique exact factor match for Sage P{g+1}")
        h = matches[0]
        mapping.append(h)
        require(expanded_term(source, g) == historical["terms"][h],
                f"Sparse term mismatch for Sage P{g+1}")
    require(mapping == list(range(23)), "Nonidentity numbering: stop and review")

    # Check the historical full tensor in the actual A/B/output convention.
    total = {}
    for g in range(23):
        for i, j, l, value in expanded_term(source, g):
            total[i, j, l] = total.get((i, j, l), 0) + value
    target = {(i * 3 + j, j * 3 + k, i * 3 + k): 1
              for i, j, k in itertools.product(range(3), repeat=3)}
    require({key: v for key, v in total.items() if v} == target,
            "Full Sage sum is not the row-major output multiplication tensor")
    require(historical["T"] == [[*key, v] for key, v in sorted(target.items())],
            "Historical T has a different index/third-factor convention")

    residual = {}
    for g in GATES:
        for i, j, l, v in expanded_term(source, g - 1):
            residual[i, j, l] = residual.get((i, j, l), 0) + v
    print(f"Pinned historical revision: {REVISION}")
    print(f"Historical JSON SHA-256: {JSON_SHA256}")
    print("Unique actual-factor mapping (Sage -> historical, one-based):")
    print(", ".join(f"P{g+1:02d}->P{h+1:02d}" for g, h in enumerate(mapping)))
    print("PASS: all 621 Lean/Sage/historical integer factor coordinates agree")
    print("PASS: all 23 expanded sparse terms agree, without normalization")
    print("PASS: all 729 full-tensor coordinates have the A/B/output convention")
    print(f"PASS: fixed residual selector {GATES}; "
          f"{sum(v != 0 for v in residual.values())} nonzero tensor coordinates")
    print("No rank-9 lower bound or characteristic-zero certificate checked here.")


if __name__ == "__main__":
    main()
