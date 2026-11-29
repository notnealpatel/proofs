#!/usr/bin/env python3
"""Exact reconstruction audit for issue #16 (stdlib only, no solver claims).

Run from any directory. All arithmetic is over Q. This exhausts the 8568
13-subsets in each mode, NOT complex rank-one four-point completions.
Historical case order/producers at ef5087e remain unavailable. The sets are
uniquely reconstructed from the issue's eight-per-mode, dim(C+T)=16 invariant.
For independent historical factor fidelity also run the existing issue-15
source audit against its pinned JSON. No network access is used here.
"""

import ast
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path

from check_laderman_nine_gate_sources import (
    ROOT, lean_tables, require, sage_tables, extract,
)


def add_scaled(target, source, scale):
    """In-place sparse exact polynomial/vector addition, removing zeros."""
    for key, value in source.items():
        value = target.get(key, 0) + scale * value
        if value:
            target[key] = value
        else:
            target.pop(key, None)


def product_of_linear_forms(v, w):
    terms = {}
    for i, a in enumerate(v):
        if a:
            for j, b in enumerate(w):
                if b:
                    monomial = tuple(sorted((i, j)))
                    terms[monomial] = terms.get(monomial, 0) + a * b
    return {monomial: coefficient for monomial, coefficient in terms.items() if coefficient}


def rank_one_locus_certificates(basis):
    """Certify x_13^2,x_14^2,x_15^2 as rational sums of 2x2 minors.

    Coordinates x_0,...,x_12 are the core; the last three basis vectors
    are selected actual slices. Gaussian elimination only DISCOVERS the
    multipliers. Each returned identity is then directly re-expanded and
    checked independently, without a Groebner basis, radical, or numerics.
    Thus a rank<=1 matrix in S must have all three residue coordinates zero
    over C (indeed any characteristic-zero field). This does not eliminate
    four external rank-one points sharing a quotient image.
    """
    def entry(i, j):
        return [row[9*i+j] for row in basis]

    minors = []
    for i, j in combinations(range(9), 2):
        for k, l in combinations(range(9), 2):
            minor = product_of_linear_forms(entry(i, k), entry(j, l))
            add_scaled(minor, product_of_linear_forms(entry(i, l), entry(j, k)), -1)
            minors.append(minor)
    echelon = {}
    for index, minor in enumerate(minors):
        row = dict(minor)
        trace = {index: Fraction(1)}
        while row:
            pivot = min(row)
            if pivot not in echelon:
                value = Fraction(row[pivot])
                echelon[pivot] = ({k: v / value for k, v in row.items()},
                                  {k: v / value for k, v in trace.items()})
                break
            value = row[pivot]
            b, btrace = echelon[pivot]
            add_scaled(row, b, -value)
            add_scaled(trace, btrace, -value)
    sizes = []
    for coordinate in range(13, 16):
        target = {(coordinate, coordinate): Fraction(1)}
        remainder = dict(target)
        multipliers = {}
        while remainder:
            pivot = min(remainder)
            require(pivot in echelon, "square not in rational span of minors")
            b, btrace = echelon[pivot]
            value = remainder[pivot]
            add_scaled(remainder, b, -value)
            add_scaled(multipliers, btrace, value)
        expanded = {}
        for index, coefficient in multipliers.items():
            add_scaled(expanded, minors[index], coefficient)
        require(expanded == target, "direct polynomial certificate identity failed")
        sizes.append(len(multipliers))
    return sizes

LEAN = ROOT / "Proofs/Sorry/BilinearComplexity/LadermanFourPoint.lean"


def rank(rows):
    """Rational row rank, using a normalized echelon basis (no floats/moduli)."""
    basis = {}
    for row in rows:
        row = list(map(Fraction, row))
        for pivot, b in sorted(basis.items()):
            x = row[pivot]
            if x:
                row = [a - x * c for a, c in zip(row, b)]
        pivot = next((j for j, x in enumerate(row) if x), None)
        if pivot is not None:
            x = row[pivot]
            basis[pivot] = [a / x for a in row]
    return len(basis)


def core_table():
    literal = extract(
        r"^def retainedGates : Fin 3 → Fin 8 → Fin 13 → Fin 18 :=\s*(!\[.*?\])\n\n",
        LEAN.read_text(),
    )
    return ast.literal_eval(literal.replace("![", "["))


def main():
    # Independent small regressions for the rank routine, including cancellation.
    require(rank([]) == 0, "empty rank")
    require(rank([[0, 1], [1, 1], [1, 0]]) == 2, "out-of-order pivots")
    require(rank([[2, 3], [4, 6]]) == 1, "dependent rows")
    require(rank([[2, 3], [4, 7]]) == 2, "rational elimination")
    source = sage_tables((ROOT / "Programs/BilinearComplexity/laderman_matrices.sage").read_text())
    require(lean_tables((ROOT / "Proofs/Sorry/BilinearComplexity/LadermanNineGate.lean").read_text()) == source,
            "accepted Lean source factors differ from Sage")
    factors = [t[:18] for t in source]
    table = core_table()
    require(len(table) == 3 and all(len(mode) == 8 for mode in table), "case shape")
    total = {
        (i, j, k): sum(factors[0][g][i] * factors[1][g][j] * factors[2][g][k]
                       for g in range(18))
        for i, j, k in product(range(9), repeat=3)
    }
    for mode in range(3):
        other = [m for m in range(3) if m != mode]
        directions = [[factors[other[0]][g][i] * factors[other[1]][g][j]
                       for i, j in product(range(9), repeat=2)] for g in range(18)]
        slices = [[sum(factors[mode][g][k] * directions[g][9*i+j] for g in range(18))
                   for i, j in product(range(9), repeat=2)] for k in range(9)]
        require(rank(directions) == 18, "complementary product map must be injective")
        require(rank(slices) == rank(factors[mode]) == 9, "slice dimension")
        for k, i, j in product(range(9), repeat=3):
            idx = [None] * 3
            idx[mode], idx[other[0]], idx[other[1]] = k, i, j
            require(slices[k][9*i+j] == total[tuple(idx)], "flattening permutation")
        # D: Q^18 -> Mat_9 is injective by rank18 above. In D-coordinates,
        # the core is the coordinate 13-plane. The images of the slices in
        # Q^18/core are EXACTLY the five omitted rows of F_mode (transposed).
        # Therefore dim(C+T)=13+rank(F_mode[omitted,:]). This is the bridge
        # that permits an exhaustive small-matrix test, not a proxy heuristic.
        histogram = Counter()
        reconstructed = []
        for omitted in combinations(range(18), 5):
            r = rank([factors[mode][g] for g in omitted])
            histogram[r] += 1
            if r == 3:
                reconstructed.append([g for g in range(18) if g not in omitted])
        require(histogram == {3: 8, 4: 936, 5: 7624}, "unexpected exhaustive census")
        require(table[mode] == reconstructed, "Lean table is not the reconstructed exact case set/order")
        for case, retained in enumerate(table[mode]):
            require(len(retained) == len(set(retained)) == 13, "core size/distinctness")
            require(all(type(g) is int and 0 <= g < 18 for g in retained), "gate index bound")
            core = [directions[g] for g in retained]
            require(rank(core) == 13, "core dimension")
            require(rank(core + slices) == 16, "direct 81-coordinate C+T rank")
            # Construct an actual 16-vector basis of S, not a proxy space.
            basis = list(core)
            extensions = []
            for k, row in enumerate(slices):
                if rank(basis + [row]) > len(basis):
                    basis.append(row)
                    extensions.append(k)
            require(len(basis) == 16 and len(extensions) == 3, "S basis")
            sizes = rank_one_locus_certificates(basis)
            omitted = [g+1 for g in range(18) if g not in retained]
            print(f"mode={mode} case={case}: omitted one-based {omitted}; "
                  f"retained one-based {[g+1 for g in retained]}")
            print(f"  S basis extends C by slices (zero-based) {extensions}; "
                  f"three exact square-in-minor identities, term counts {sizes}")
        print(f"PASS mode {mode}: D=18, T=9, all 8568 subsets exhausted; "
              f"rank(S) census {dict(sorted((13+r,n) for r,n in histogram.items()))}")
    print("PASS: exact 24 reconstructed Lean core lists and all direct ranks over Q")
    print("These rank identities remain valid over C (integer matrices, characteristic zero).")
    print("PASS: 72 directly expanded rational polynomial identities: rank<=1 locus of S lies in C")
    print("NOT checked: historical case order, GF(2) exhaustion, formal reduction, or external four-point elimination.")
    print("No ordinary four-point completion or full nonexistence certificate has been established.")


if __name__ == "__main__":
    main()
