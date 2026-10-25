#!/opt/sage-10.9/bin/python
"""Exact bounded checks of Dong--Ji's final distinct-part conjecture.

Run from the repository root with:

    /opt/sage-10.9/bin/python \
      Proofs/Sorry/Mining/Enumerative/DongJiExperiments.py

This script uses Sage's actual partition enumerator for a small independent
check and exact integer arithmetic throughout.  It writes no files.
"""

from __future__ import annotations

import platform
import sys
from time import perf_counter

import sage.version
from sage.all import Partitions, PolynomialRing, ZZ

CENTER_MIN = 1
CENTER_MAX = 2000
ENUM_MAX = 35
THRESHOLDS = {"A": 230, "B": 272, "I": 267}

# Literal list printed in paper.tex near lines 131--134.  It is deliberately
# not repaired here: the source example itself is one of the audited inputs.
PAPER_Q9_LITERAL = [
    (9,),
    (8, 1),
    (7, 2),
    (6, 3),
    (6, 2, 1),
    (5, 3),
    (5, 2, 1),
    (4, 3, 2),
]

# Direct hand enumeration of the first few distinct-part partitions, written
# in Sage's decreasing-part convention.  The empty partition is included.
HAND_PARTITIONS = {
    0: [()],
    1: [(1,)],
    2: [(2,)],
    3: [(3,), (2, 1)],
    4: [(4,), (3, 1)],
    5: [(5,), (4, 1), (3, 2)],
}


def distinct_partition_numbers(limit: int) -> list[int]:
    """Return coefficients through limit of prod_{j>=1}(1+x^j).

    After part j is processed, descending updates count subsets of
    {1,...,j}; hence each positive part is used at most once and order is not
    counted.  In particular, q[0] starts at one for the empty subset.
    """
    q = [0] * (limit + 1)
    q[0] = 1
    for part in range(1, limit + 1):
        for total in range(limit, part - 1, -1):
            q[total] += q[total - part]
    return q


def invariants(window: list[int] | tuple[int, ...]) -> tuple[int, int, int]:
    """Evaluate the paper's A, B, I on exactly five consecutive values."""
    if len(window) != 5:
        raise ValueError("invariants requires exactly five values")
    a0, a1, a2, a3, a4 = window
    A = a0 * a4 - 4 * a1 * a3 + 3 * a2**2
    B = (
        -a0 * a2 * a4
        + a2**3
        + a0 * a3**2
        + a1**2 * a4
        - 2 * a1 * a2 * a3
    )
    I = A**3 - 27 * B**2
    return A, B, I


def compact_ranges(indices: list[int]) -> str:
    """Compact a sorted integer list without hiding isolated failures."""
    if not indices:
        return "none"
    runs: list[str] = []
    start = previous = indices[0]
    for value in indices[1:]:
        if value == previous + 1:
            previous = value
            continue
        runs.append(str(start) if start == previous else f"{start}-{previous}")
        start = previous = value
    runs.append(str(start) if start == previous else f"{start}-{previous}")
    return ",".join(runs)


def fail(message: str) -> None:
    print(f"FATAL: {message}", file=sys.stderr)
    raise SystemExit(1)


def main() -> None:
    started = perf_counter()
    print("Dong--Ji distinct-part quartic-invariant experiment")
    print("command=/opt/sage-10.9/bin/python Proofs/Sorry/Mining/Enumerative/DongJiExperiments.py")
    print(f"sys.executable={sys.executable}")
    print(f"python={sys.version.replace(chr(10), ' ')}")
    print(f"sage={sage.version.version}")
    print(f"platform={platform.platform()}")
    print(f"center_range={CENTER_MIN}..{CENTER_MAX}")
    print(f"q_range=0..{CENTER_MAX + 3}")
    print(f"small_enumeration_range=0..{ENUM_MAX}")
    print("arithmetic=Python arbitrary-precision integers and Sage ZZ polynomials")

    t0 = perf_counter()
    q = distinct_partition_numbers(CENTER_MAX + 3)
    dp_elapsed = perf_counter() - t0
    if q[0] != 1:
        fail(f"empty-object convention broken: q(0)={q[0]}")
    print(f"dp_elapsed_seconds={dp_elapsed:.6f}")

    print("\n[hand/Sage small objects]")
    hand_mismatches = []
    for n, expected in HAND_PARTITIONS.items():
        actual = [tuple(int(part) for part in partition) for partition in Partitions(n, max_slope=-1)]
        print(f"n={n} objects={actual}")
        if actual != expected:
            hand_mismatches.append((n, expected, actual))
    print(f"hand_mismatches={hand_mismatches or 'none'}")
    if hand_mismatches:
        fail("Sage small objects differ from direct hand enumeration")

    print("\n[source q(9) example audit]")
    source_invalid = [parts for parts in PAPER_Q9_LITERAL if sum(parts) != 9]
    sage_q9 = [tuple(int(part) for part in partition) for partition in Partitions(9, max_slope=-1)]
    source_valid_set = {parts for parts in PAPER_Q9_LITERAL if sum(parts) == 9 and len(set(parts)) == len(parts)}
    sage_q9_set = set(sage_q9)
    print(f"paper_literal={PAPER_Q9_LITERAL}")
    print(f"paper_entries_not_summing_to_9={source_invalid}")
    print(f"sage_distinct_partitions_of_9={sage_q9}")
    print(f"valid_paper_entries_missing_from_sage={sorted(source_valid_set - sage_q9_set, reverse=True) or 'none'}")
    print(f"sage_entries_missing_from_paper_literal={sorted(sage_q9_set - set(PAPER_Q9_LITERAL), reverse=True) or 'none'}")
    print(f"paper_stated_count=8 sage_count={len(sage_q9)} dp_q9={q[9]}")

    print("\n[independent enumeration check 0..35]")
    t0 = perf_counter()
    enum_counts: list[int] = []
    enum_mismatches = []
    print("n dp_q sage_iterated_count")
    for n in range(ENUM_MAX + 1):
        # Iterating actual objects avoids treating cardinality() as an
        # independent oracle when it might invoke another counting routine.
        count = sum(1 for _ in Partitions(n, max_slope=-1))
        enum_counts.append(count)
        print(f"{n} {q[n]} {count}")
        if q[n] != count:
            enum_mismatches.append((n, q[n], count))
    enum_elapsed = perf_counter() - t0
    print(f"enumeration_mismatches={enum_mismatches or 'none'}")
    print(f"enumeration_elapsed_seconds={enum_elapsed:.6f}")
    if enum_mismatches:
        fail("descending DP disagrees with Sage object enumeration")

    print("\n[exact Sage polynomial check 0..35]")
    t0 = perf_counter()
    ring = PolynomialRing(ZZ, "x")
    x = ring.gen()
    product = ring.one()
    # Terms with exponent > 35 cannot affect coefficients through degree 35.
    for part in range(1, ENUM_MAX + 1):
        product *= 1 + x**part
    polynomial_coefficients = [int(product[n]) for n in range(ENUM_MAX + 1)]
    polynomial_mismatches = [
        (n, q[n], polynomial_coefficients[n])
        for n in range(ENUM_MAX + 1)
        if q[n] != polynomial_coefficients[n]
    ]
    polynomial_elapsed = perf_counter() - t0
    print(f"coefficient_list={polynomial_coefficients}")
    print(f"polynomial_mismatches={polynomial_mismatches or 'none'}")
    print(f"polynomial_elapsed_seconds={polynomial_elapsed:.6f}")
    if polynomial_mismatches:
        fail("descending DP disagrees with exact Sage polynomial product")

    print("\n[counterexample-first invariant scan]")
    t0 = perf_counter()
    rows: dict[int, tuple[tuple[int, ...], tuple[int, int, int]]] = {}
    values: dict[str, dict[int, int]] = {name: {} for name in THRESHOLDS}
    for n in range(CENTER_MIN, CENTER_MAX + 1):
        window = tuple(q[n - 1 : n + 4])
        triple = invariants(window)
        rows[n] = (window, triple)
        for name, value in zip(("A", "B", "I"), triple):
            values[name][n] = value
    scan_elapsed = perf_counter() - t0

    claimed_range_counterexamples: dict[str, list[int]] = {}
    for name in ("A", "B", "I"):
        threshold = THRESHOLDS[name]
        negatives = [n for n in range(CENTER_MIN, CENTER_MAX + 1) if values[name][n] < 0]
        zeros = [n for n in range(CENTER_MIN, CENTER_MAX + 1) if values[name][n] == 0]
        failures = sorted(negatives + zeros)
        in_claimed_range = [n for n in failures if n >= threshold]
        claimed_range_counterexamples[name] = in_claimed_range
        last_failure = failures[-1] if failures else None
        observed_tail_start = last_failure + 1 if last_failure is not None else CENTER_MIN
        print(f"{name}:")
        print(f"  claimed_strict_positivity_start={threshold}")
        print(f"  negatives_count={len(negatives)} indices={compact_ranges(negatives)}")
        print(f"  zeros_count={len(zeros)} indices={compact_ranges(zeros)}")
        print(f"  nonpositive_count={len(failures)} indices={compact_ranges(failures)}")
        print(f"  last_nonpositive_in_1..2000={last_failure}")
        print(f"  observed_strictly_positive_tail_start_through_2000={observed_tail_start}")
        print(f"  counterexamples_in_claimed_range={compact_ranges(in_claimed_range)}")

    print(f"scan_elapsed_seconds={scan_elapsed:.6f}")

    print("\n[claimed boundaries and preceding centers]")
    for name in ("A", "B", "I"):
        threshold = THRESHOLDS[name]
        position = ("A", "B", "I").index(name)
        for n in (threshold - 1, threshold):
            window, triple = rows[n]
            print(
                f"{name} center={n} q_window={window} "
                f"{name}_value={triple[position]} all_invariants={triple}"
            )

    print("\n[diagnostics]")
    print("source_indexing=(a0,a1,a2,a3,a4)=(q(n-1),q(n),q(n+1),q(n+2),q(n+3))")
    print("strict_positivity_failure_means=value<=0")
    print("all_computations_exact=yes")
    print(f"total_elapsed_seconds={perf_counter() - started:.6f}")
    any_counterexamples = any(claimed_range_counterexamples.values())
    print(f"counterexamples_at_or_above_claimed_thresholds={'yes' if any_counterexamples else 'none in executed ranges'}")
    print("scope=finite check only; no assertion is made for centers above 2000")
    if any_counterexamples:
        fail("at least one conjectured positivity range has a checked nonpositive value")
    print("status=PASS")


if __name__ == "__main__":
    main()
