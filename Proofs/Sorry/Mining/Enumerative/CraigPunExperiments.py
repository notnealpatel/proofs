#!/opt/sage-10.9/bin/python
"""Exact bounded Craig--Pun k-regular-partition experiments.

Run from the repository root with:

    SAGEDOC_PYTHON=/opt/sage-10.9/bin/python /opt/sage-10.9/bin/python \
      Proofs/Sorry/Mining/Enumerative/CraigPunExperiments.py

The source object is an unordered integer partition with no part divisible by
k.  All coefficient, inequality, gcd, and polynomial-root calculations are
exact.  The script writes no files.
"""

from __future__ import annotations

import os
import platform
import sys
from math import comb
from time import perf_counter

import sage.version
from sage.all import Partitions, PolynomialRing, QQ, ZZ

MAX_SHIFT = 600
MAX_DEGREE = 4
COUNT_MAX = MAX_SHIFT + MAX_DEGREE
ENUM_MAX = 30
PRODUCT_MAX = 30
K_VALUES = (2, 3, 4, 5)

# Craig--Pun, arXiv:1911.05264v4, Remark 1.3 after Corollary 1.2. These are
# Jensen shifts, not the centers used in the neighbor inequalities.
JENSEN_CUTOFFS = {
    2: {2: 32, 3: 57, 4: 16, 5: 41},
    3: {2: 120, 3: 184, 4: 63, 5: 136},
    4: {2: 266, 3: 390, 4: 137, 5: 294},
}

# The same degree-2 and degree-3 assertions as reported by Dong--Ji, now
# indexed by the inequality center n = (Jensen shift) + 1.
LC_CENTERS = {2: 33, 3: 58, 4: 17, 5: 42}
HT_CENTERS = {2: 121, 3: 185, 4: 64, 5: 137}

# Direct hand lists of source objects for n=0,...,5.  Tuples are decreasing,
# following Sage's display convention; () is the unique empty partition.
HAND_OBJECTS = {
    2: {
        0: [()],
        1: [(1,)],
        2: [(1, 1)],
        3: [(3,), (1, 1, 1)],
        4: [(3, 1), (1, 1, 1, 1)],
        5: [(5,), (3, 1, 1), (1, 1, 1, 1, 1)],
    },
    3: {
        0: [()],
        1: [(1,)],
        2: [(2,), (1, 1)],
        3: [(2, 1), (1, 1, 1)],
        4: [(4,), (2, 2), (2, 1, 1), (1, 1, 1, 1)],
        5: [(5,), (4, 1), (2, 2, 1), (2, 1, 1, 1), (1, 1, 1, 1, 1)],
    },
    4: {
        0: [()],
        1: [(1,)],
        2: [(2,), (1, 1)],
        3: [(3,), (2, 1), (1, 1, 1)],
        4: [(3, 1), (2, 2), (2, 1, 1), (1, 1, 1, 1)],
        5: [(5,), (3, 2), (3, 1, 1), (2, 2, 1), (2, 1, 1, 1), (1, 1, 1, 1, 1)],
    },
    5: {
        0: [()],
        1: [(1,)],
        2: [(2,), (1, 1)],
        3: [(3,), (2, 1), (1, 1, 1)],
        4: [(4,), (3, 1), (2, 2), (2, 1, 1), (1, 1, 1, 1)],
        5: [(4, 1), (3, 2), (3, 1, 1), (2, 2, 1), (2, 1, 1, 1), (1, 1, 1, 1, 1)],
    },
}


def fail(message: str) -> None:
    print(f"FATAL: {message}", file=sys.stderr)
    raise SystemExit(1)


def compact_ranges(indices: list[int]) -> str:
    """Represent a sorted integer list without suppressing isolated values."""
    if not indices:
        return "none"
    ans: list[str] = []
    start = previous = indices[0]
    for value in indices[1:]:
        if value == previous + 1:
            previous = value
            continue
        ans.append(str(start) if start == previous else f"{start}-{previous}")
        start = previous = value
    ans.append(str(start) if start == previous else f"{start}-{previous}")
    return ",".join(ans)


def source_objects(k: int, n: int) -> list[tuple[int, ...]]:
    """Iterate actual Sage partitions, then apply the paper's part filter."""
    return [
        tuple(int(part) for part in partition)
        for partition in Partitions(n)
        if all(int(part) % k != 0 for part in partition)
    ]


def k_regular_numbers(k: int, limit: int) -> list[int]:
    """Count unordered partitions using unlimited parts not divisible by k."""
    values = [0] * (limit + 1)
    values[0] = 1
    for part in range(1, limit + 1):
        if part % k == 0:
            continue
        # Ascending totals allow arbitrary repetition of this allowed part.
        for total in range(part, limit + 1):
            values[total] += values[total - part]
    return values


def product_coefficients(k: int, limit: int, ring, x):
    """Return two exact finite products, both sufficient through x^limit.

    The first is the allowed-part product.  The second expands the paper's
    product ratio as bounded multiplicities 0,...,k-1.  Their object classes
    differ, but their coefficient sequences agree by product cancellation.
    """
    allowed = ring.one()
    for part in range(1, limit + 1):
        if part % k != 0:
            allowed *= sum((x ** (multiplicity * part) for multiplicity in range(limit // part + 1)), ring.zero())
    bounded = ring.one()
    for part in range(1, limit + 1):
        bounded *= sum((x ** (multiplicity * part) for multiplicity in range(k)), ring.zero())
    return (
        [int(allowed[n]) for n in range(limit + 1)],
        [int(bounded[n]) for n in range(limit + 1)],
    )


def jensen_polynomial(values: list[int], degree: int, shift: int, ring, x):
    """J_{p_k}^{d,n}(X) with exactly the source's binomial weights."""
    return ring([ZZ(comb(degree, j)) * ZZ(values[shift + j]) for j in range(degree + 1)])


def root_profile(poly) -> tuple[bool, bool, int, int, int]:
    """Exact all-real test retaining repeated roots as hyperbolic.

    For characteristic zero, poly/gcd(poly,poly') has every distinct root
    once.  Sage's number_of_real_roots invokes exact PARI polsturm and counts
    roots without multiplicity.  Therefore equality with the radical degree
    is equivalent to all roots of the original polynomial being real.
    """
    degree = int(poly.degree())
    repeated_factor = poly.gcd(poly.derivative())
    radical = poly // repeated_factor
    radical_degree = int(radical.degree())
    distinct_real = int(radical.number_of_real_roots())
    hyperbolic = distinct_real == radical_degree
    repeated = int(repeated_factor.degree()) > 0
    return hyperbolic, repeated, degree, radical_degree, distinct_real


def lc_value(values: list[int], n: int) -> int:
    return values[n] ** 2 - values[n - 1] * values[n + 1]


def ht_value(values: list[int], n: int) -> int:
    a0, a1, a2, a3 = values[n - 1 : n + 3]
    first = a1**2 - a0 * a2
    second = a2**2 - a1 * a3
    cross = a1 * a2 - a0 * a3
    return 4 * first * second - cross**2


def main() -> None:
    started = perf_counter()
    print("Craig--Pun exact k-regular partition experiment")
    print("command=SAGEDOC_PYTHON=/opt/sage-10.9/bin/python /opt/sage-10.9/bin/python Proofs/Sorry/Mining/Enumerative/CraigPunExperiments.py")
    print(f"sys.executable={sys.executable}")
    print(f"SAGEDOC_PYTHON={os.environ.get('SAGEDOC_PYTHON', '<unset>')}")
    print(f"python={sys.version.replace(chr(10), ' ')}")
    print(f"sage={sage.version.version}")
    print(f"platform={platform.platform()}")
    print(f"k_values={K_VALUES}")
    print(f"coefficient_range=0..{COUNT_MAX}")
    print(f"Jensen_shift_scan=0..{MAX_SHIFT}")
    print(f"inequality_center_scan=1..{MAX_SHIFT}")
    print("root_method=QQ polynomial; gcd with derivative; exact Sage/PARI polsturm distinct-real-root count")
    print("hyperbolic=all roots real, with repeated real roots accepted")

    expected_python = "/opt/sage-10.9/bin/python"
    if os.path.realpath(sys.executable) != os.path.realpath(expected_python):
        fail(f"wrong Python executable: expected {expected_python}")
    sagedoc_python = os.environ.get("SAGEDOC_PYTHON")
    if sagedoc_python is not None and os.path.realpath(sagedoc_python) != os.path.realpath(expected_python):
        fail(f"SAGEDOC_PYTHON does not name the tested Sage interpreter: {sagedoc_python}")

    t0 = perf_counter()
    counts = {k: k_regular_numbers(k, COUNT_MAX) for k in K_VALUES}
    print(f"dp_elapsed_seconds={perf_counter() - t0:.6f}")
    for k in K_VALUES:
        if counts[k][0] != 1:
            fail(f"p_{k}(0) is not one")

    print("\n[hand objects n=0..5]")
    hand_mismatches = []
    for k in K_VALUES:
        for n in range(6):
            actual = source_objects(k, n)
            expected = HAND_OBJECTS[k][n]
            print(f"k={k} n={n} objects={actual} count={counts[k][n]}")
            if actual != expected or len(actual) != counts[k][n]:
                hand_mismatches.append((k, n, expected, actual, counts[k][n]))
    print(f"hand_mismatches={hand_mismatches or 'none'}")
    if hand_mismatches:
        fail("hand lists, Sage source-object iteration, and DP do not agree")

    print("\n[independent Sage source-object iteration 0..30]")
    t0 = perf_counter()
    enumeration_mismatches = []
    for k in K_VALUES:
        iterated = [len(source_objects(k, n)) for n in range(ENUM_MAX + 1)]
        expected = counts[k][: ENUM_MAX + 1]
        mismatch = [(n, expected[n], iterated[n]) for n in range(ENUM_MAX + 1) if expected[n] != iterated[n]]
        enumeration_mismatches.extend((k, *row) for row in mismatch)
        print(f"k={k} counts={iterated} mismatches={mismatch or 'none'}")
    print(f"enumeration_elapsed_seconds={perf_counter() - t0:.6f}")
    if enumeration_mismatches:
        fail(f"DP disagrees with source-object iteration: {enumeration_mismatches}")

    print("\n[Sage regular= keyword semantic probe]")
    for k in K_VALUES:
        source_at_k = source_objects(k, k)
        sage_regular_at_k = [tuple(map(int, p)) for p in Partitions(k, regular=k)]
        print(f"k={k} source_no_divisible_part_objects_at_n=k={source_at_k}")
        print(f"k={k} Sage_Partitions_regular_objects_at_n=k={sage_regular_at_k}")
    print("constructor_used_for_main_counts=no; source filter is literal no-part-divisible-by-k")

    print("\n[exact generating-product coefficients 0..30]")
    ring_z = PolynomialRing(ZZ, "z")
    z = ring_z.gen()
    t0 = perf_counter()
    product_mismatches = []
    for k in K_VALUES:
        allowed, bounded = product_coefficients(k, PRODUCT_MAX, ring_z, z)
        dp = counts[k][: PRODUCT_MAX + 1]
        mismatch = [(n, dp[n], allowed[n], bounded[n]) for n in range(PRODUCT_MAX + 1) if not (dp[n] == allowed[n] == bounded[n])]
        product_mismatches.extend((k, *row) for row in mismatch)
        print(f"k={k} coefficients={dp} mismatches={mismatch or 'none'}")
    print(f"product_elapsed_seconds={perf_counter() - t0:.6f}")
    if product_mismatches:
        fail(f"DP/product coefficient disagreement: {product_mismatches}")

    print("\n[q: distinct parts versus odd parts, bounded 0..30]")
    q_mismatches = []
    distinct_counts = []
    odd_counts = []
    for n in range(ENUM_MAX + 1):
        distinct = sum(1 for p in Partitions(n) if len(set(map(int, p))) == len(p))
        odd = len(source_objects(2, n))
        distinct_counts.append(distinct)
        odd_counts.append(odd)
        if distinct != odd or odd != counts[2][n]:
            q_mismatches.append((n, distinct, odd, counts[2][n]))
    print(f"distinct_counts={distinct_counts}")
    print(f"odd_part_counts={odd_counts}")
    print(f"mismatches={q_mismatches or 'none'}")
    print("scope=count equality only on 0..30; object sets differ and no bijection/Lean bridge is asserted")
    if q_mismatches:
        fail("bounded distinct/odd coefficient comparison failed")

    ring_x = PolynomialRing(QQ, "X")
    x = ring_x.gen()
    print("\n[exact Jensen hyperbolicity scan]")
    t0 = perf_counter()
    profiles: dict[tuple[int, int, int], tuple[bool, bool, int, int, int]] = {}
    for k in K_VALUES:
        for degree in (2, 3, 4):
            for shift in range(MAX_SHIFT + 1):
                polynomial = jensen_polynomial(counts[k], degree, shift, ring_x, x)
                if int(polynomial.degree()) != degree:
                    fail(f"degree drop at k={k}, d={degree}, shift={shift}: {polynomial}")
                profiles[k, degree, shift] = root_profile(polynomial)

    jensen_tail_counterexamples = []
    for degree in (2, 3, 4):
        for k in K_VALUES:
            cutoff = JENSEN_CUTOFFS[degree][k]
            failures = [n for n in range(MAX_SHIFT + 1) if not profiles[k, degree, n][0]]
            tail_failures = [n for n in failures if n >= cutoff]
            repeated_hyperbolic = [n for n in range(MAX_SHIFT + 1) if profiles[k, degree, n][0] and profiles[k, degree, n][1]]
            before = profiles[k, degree, cutoff - 1]
            at = profiles[k, degree, cutoff]
            last_failure = failures[-1] if failures else None
            observed_start = (last_failure + 1) if last_failure is not None else 0
            print(
                f"k={k} d={degree} conjectural_shift_cutoff={cutoff} "
                f"preceding_shift={cutoff-1} preceding_profile={before} "
                f"cutoff_profile={at} failures_at_or_above_cutoff={compact_ranges(tail_failures)} "
                f"last_failure_in_0..600={last_failure} observed_tail_start_through_600={observed_start} "
                f"repeated_hyperbolic_shifts={compact_ranges(repeated_hyperbolic)}"
            )
            if before[0] or not at[0] or observed_start != cutoff:
                fail(f"conjectural minimum boundary mismatch at k={k}, d={degree}, cutoff={cutoff}: before={before}, at={at}, observed_start={observed_start}")
            jensen_tail_counterexamples.extend((k, degree, n) for n in tail_failures)
    print("profile_fields=(hyperbolic,repeated,degree,radical_degree,distinct_real_roots)")
    print(f"jensen_scan_elapsed_seconds={perf_counter() - t0:.6f}")
    if jensen_tail_counterexamples:
        fail(f"counterexamples at/above a conjectural Jensen cutoff: {jensen_tail_counterexamples}")

    print("\n[Dong--Ji weak signed inequalities and shift recovery]")
    t0 = perf_counter()
    inequality_counterexamples = []
    equivalence_mismatches = []
    for k in K_VALUES:
        lc_cutoff = LC_CENTERS[k]
        ht_cutoff = HT_CENTERS[k]
        lc_values = {n: lc_value(counts[k], n) for n in range(1, MAX_SHIFT + 1)}
        ht_values = {n: ht_value(counts[k], n) for n in range(1, MAX_SHIFT + 1)}
        lc_failures = [n for n, value in lc_values.items() if value < 0]
        ht_failures = [n for n, value in ht_values.items() if value < 0]
        lc_zeros = [n for n, value in lc_values.items() if value == 0]
        ht_zeros = [n for n, value in ht_values.items() if value == 0]
        lc_tail_failures = [n for n in lc_failures if n >= lc_cutoff]
        ht_tail_failures = [n for n in ht_failures if n >= ht_cutoff]
        inequality_counterexamples.extend(("LC", k, n) for n in lc_tail_failures)
        inequality_counterexamples.extend(("HT", k, n) for n in ht_tail_failures)

        for center in range(1, MAX_SHIFT + 1):
            quadratic_hyperbolic = profiles[k, 2, center - 1][0]
            cubic_hyperbolic = profiles[k, 3, center - 1][0]
            if quadratic_hyperbolic != (lc_values[center] >= 0):
                equivalence_mismatches.append(("LC", k, center, lc_values[center], quadratic_hyperbolic))
            if cubic_hyperbolic != (ht_values[center] >= 0):
                equivalence_mismatches.append(("HT", k, center, ht_values[center], cubic_hyperbolic))

        print(
            f"k={k} LC_center_cutoff={lc_cutoff} recovered_Jensen_shift={lc_cutoff-1} "
            f"value_at_preceding_center={lc_values[lc_cutoff-1]} value_at_cutoff={lc_values[lc_cutoff]} "
            f"negative_at_or_above_cutoff={compact_ranges(lc_tail_failures)} zeros_1..600={compact_ranges(lc_zeros)} "
            f"last_negative_1..600={lc_failures[-1] if lc_failures else None}"
        )
        print(
            f"k={k} HT_center_cutoff={ht_cutoff} recovered_Jensen_shift={ht_cutoff-1} "
            f"value_at_preceding_center={ht_values[ht_cutoff-1]} value_at_cutoff={ht_values[ht_cutoff]} "
            f"negative_at_or_above_cutoff={compact_ranges(ht_tail_failures)} zeros_1..600={compact_ranges(ht_zeros)} "
            f"last_negative_1..600={ht_failures[-1] if ht_failures else None}"
        )
    print(f"Jensen_signed_formula_equivalence_mismatches={equivalence_mismatches or 'none'}")
    print(f"inequality_scan_elapsed_seconds={perf_counter() - t0:.6f}")
    if equivalence_mismatches:
        fail("signed formulas disagree with exact hyperbolicity")
    if inequality_counterexamples:
        fail(f"counterexamples at/above a Dong--Ji center cutoff: {inequality_counterexamples}")

    print("\n[diagnostics]")
    print("LC(n)=p_k(n)^2-p_k(n-1)*p_k(n+1); weak success means LC(n)>=0")
    print("HT(n)=4*(p_k(n)^2-p_k(n-1)*p_k(n+1))*(p_k(n+1)^2-p_k(n)*p_k(n+2))-(p_k(n)*p_k(n+1)-p_k(n-1)*p_k(n+2))^2; weak success means HT(n)>=0")
    print("a repeated-root polynomial is recorded separately but is not a hyperbolicity failure")
    print("all_computations_exact=yes")
    print("scope=finite coefficients through 604; shifts and centers through 600; no claim beyond executed bounds")
    print(f"total_elapsed_seconds={perf_counter() - started:.6f}")
    print("status=PASS")


if __name__ == "__main__":
    main()
