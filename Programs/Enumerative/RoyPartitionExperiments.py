#!/opt/sage-10.9/bin/python
"""Exact bounded audits for Tables 2 and 4 of arXiv:2404.03153.

Run with:
  SAGEDOC_PYTHON=/opt/sage-10.9/bin/python /opt/sage-10.9/bin/python \
    Programs/Enumerative/RoyPartitionExperiments.py

The dynamic program counts unordered partitions: denominations are the outer
loop and totals are the inner increasing loop.  Sage ``Partitions(...,
parts_in=...)`` iteration is used only for the independent small-object check.
"""

from __future__ import annotations

import os
import sys
from time import perf_counter

from sage.all import Partitions
from sage.version import version as sage_version

POWER_TABLE_BOUND = 250
MARY_TABLE_BOUND = 250
ENUMERATION_BOUND = 30
LOG_MARGIN = 1000
EXPECTED_PYTHON = "/opt/sage-10.9/bin/python"


def denominations_power(k: int, limit: int) -> list[int]:
    ans = []
    root = 1
    while root**k <= limit:
        ans.append(root**k)
        root += 1
    return ans


def denominations_mary(base: int, limit: int) -> list[int]:
    ans = []
    power = 1
    while power <= limit:
        ans.append(power)
        power *= base
    return ans


def coin_change(allowed: list[int], limit: int) -> list[int]:
    """Counts unordered multisets of distinct denominations, with count(0)=1."""
    counts = [0] * (limit + 1)
    counts[0] = 1
    for part in allowed:
        for total in range(part, limit + 1):
            counts[total] += counts[total - part]
    return counts


def sign_name(delta: int) -> str:
    return "equality" if delta == 0 else ("failure" if delta < 0 else "strict")


# Table 2 is written under n >= m.  These are its finite equality rows.
POWER_EQUAL = {
    1: {1, 2, 4, 5, 6, 9, 10, 13, 14, 18, 22},
    2: {4, 5, 9, 13},
    3: {4},
    4: {5, 6, 7},
    5: {5, 6, 8, 11, 15},
    6: {8, 10, 12, 14},
    7: {8, 9, 12, 13, 19},
}
POWER_FAILURE_FINITE = {
    5: {7},
    6: {6, 7, 11, 15},
    7: {7, 10, 11, 14, 15},
}
# The first three failure rows are complements.  Keep their source exclusions,
# including exclusions which contradict the heading n >= m.
POWER_FAILURE_EXCLUDED = {
    1: {1, 2, 4, 5, 6, 9, 10, 13, 14, 18, 22},
    2: {1, 4, 5, 9, 13},
    3: {1, 2, 4},
}


def expected_power(m: int, n: int) -> str:
    if n in POWER_EQUAL.get(m, set()):
        return "equality"
    if m in POWER_FAILURE_EXCLUDED and n not in POWER_FAILURE_EXCLUDED[m]:
        return "failure"
    if n in POWER_FAILURE_FINITE.get(m, set()):
        return "failure"
    return "strict"


def mary_raw_claims(base: int, bound: int) -> tuple[set[tuple[int, int]], set[tuple[int, int]]]:
    """Transcribe Table 4 literally; retain its explicit beta < alpha entries."""
    eq: set[tuple[int, int]] = set()
    fail: set[tuple[int, int]] = set()

    def add_progression(target: set[tuple[int, int]], alpha: int, residues: set[int]):
        # The table heading imposes beta >= alpha on its infinite congruence rows.
        for beta in range(alpha, bound + 1):
            if beta % base in residues:
                target.add((alpha, beta))

    if base == 2:
        add_progression(eq, 1, {0})
        eq.update({(2, 2), (2, 3), (3, 9)})
        fail.update({(3, 3), (3, 5), (3, 7)})
    elif base == 3:
        add_progression(eq, 1, {0, 1})
        add_progression(eq, 2, {0})
        eq.update({(8, 7), (8, 8)})
        add_progression(fail, 1, {2})
        add_progression(fail, 2, {1, 2})
        fail.add((4, 8))
        fail.update((5, beta) for beta in (4, 5, 7, 8))
    elif base == 4:
        add_progression(eq, 1, {0, 1, 2})
        add_progression(eq, 2, {0, 1})
        add_progression(eq, 3, {0})
        eq.update((5, beta) for beta in (7, 11, 15))
        eq.update((6, beta) for beta in (6, 7, 10, 11, 14, 15))
        eq.update((7, beta) for beta in (7, 9, 10, 11, 13, 14, 15))
        add_progression(fail, 1, {3})
        add_progression(fail, 2, {2, 3})
        add_progression(fail, 3, {1, 2, 3})
    elif base == 5:
        add_progression(eq, 1, {0, 1, 2, 3})
        add_progression(eq, 2, {0, 1, 2})
        add_progression(eq, 3, {0, 1})
        add_progression(eq, 4, {0})
        # Literal rectangular ranges in the source, including beta < alpha.
        eq.update((alpha, beta) for alpha in range(7, 10) for beta in range(6, 10))
        add_progression(fail, 1, {4})
        add_progression(fail, 2, {3, 4})
        add_progression(fail, 3, {2, 3, 4})
        add_progression(fail, 4, {1, 2, 3, 4})
    else:
        raise ValueError(base)
    return eq, fail


def canonical(pair: tuple[int, int]) -> tuple[int, int]:
    a, b = pair
    return (a, b) if a <= b else (b, a)


def audit_power_table() -> tuple[list[int], float]:
    started = perf_counter()
    bound = POWER_TABLE_BOUND
    p2 = coin_change(denominations_power(2, 2 * bound), 2 * bound)
    mismatches = []
    signs = {"equality": 0, "failure": 0, "strict": 0}
    for m in range(1, bound + 1):
        for n in range(m, bound + 1):
            delta = p2[m] * p2[n] - p2[m + n]
            actual = sign_name(delta)
            signs[actual] += 1
            wanted = expected_power(m, n)
            if actual != wanted:
                mismatches.append((m, n, wanted, actual, p2[m], p2[n], p2[m + n], delta))
    out_of_domain_references = sorted(
        (m, n)
        for m, excluded in POWER_FAILURE_EXCLUDED.items()
        for n in excluded
        if n < m
    )
    elapsed = perf_counter() - started
    print("TABLE 2: square-power partitions (counterexample-first)")
    print(f"  ordered search: 1 <= m <= n <= {bound}; pair order is lexicographic (m,n)")
    print(f"  actual sign totals: {signs}")
    print(f"  classification mismatches: {len(mismatches)}")
    print(f"  first mismatch: {mismatches[0] if mismatches else 'none in the bounded search'}")
    print(f"  source exclusion constants outside n>=m: {out_of_domain_references}")
    print(f"  elapsed_seconds: {elapsed:.6f}")
    return p2, elapsed


def audit_mary_table() -> tuple[dict[int, list[int]], float]:
    started = perf_counter()
    bound = MARY_TABLE_BOUND
    all_counts: dict[int, list[int]] = {}
    print("TABLE 4: m-ary partitions (counterexample-first)")
    print(
        f"  ordered search for each base: 1 <= alpha <= beta <= {bound}; "
        "pair order is lexicographic (alpha,beta)"
    )
    global_first = None
    for base in range(2, 6):
        counts = coin_change(denominations_mary(base, 2 * bound), 2 * bound)
        all_counts[base] = counts
        raw_eq, raw_fail = mary_raw_claims(base, bound)
        illegal = sorted((label, a, b) for label, claims in (("equality", raw_eq), ("failure", raw_fail))
                         for a, b in claims if b < a)

        # First test every literal table claim, even the ones that violate the
        # heading.  Then enforce the heading without silently transposing rows.
        raw_claimed_wrong = []
        for label, claims in (("equality", raw_eq), ("failure", raw_fail)):
            for alpha, beta in sorted(claims):
                delta = counts[alpha] * counts[beta] - counts[alpha + beta]
                actual = sign_name(delta)
                if actual != label:
                    raw_claimed_wrong.append(
                        (alpha, beta, label, actual, counts[alpha], counts[beta],
                         counts[alpha + beta], delta)
                    )

        ordered_eq = {(a, b) for a, b in raw_eq if a <= b}
        ordered_fail = {(a, b) for a, b in raw_fail if a <= b}
        overlap = sorted(ordered_eq & ordered_fail)
        assert not overlap, (base, overlap)
        ordered_mismatches = []
        actual_signs = {"equality": 0, "failure": 0, "strict": 0}
        for alpha in range(1, bound + 1):
            for beta in range(alpha, bound + 1):
                pair = (alpha, beta)
                wanted = ("equality" if pair in ordered_eq
                          else ("failure" if pair in ordered_fail else "strict"))
                delta = counts[alpha] * counts[beta] - counts[alpha + beta]
                actual = sign_name(delta)
                actual_signs[actual] += 1
                if wanted != actual:
                    ordered_mismatches.append(
                        (alpha, beta, wanted, actual, counts[alpha], counts[beta],
                         counts[alpha + beta], delta)
                    )

        # Because the tested product is symmetric, also expose (but do not adopt)
        # the natural repair that transposes each illegal source pair.
        canonical_eq = {canonical(pair) for pair in raw_eq}
        canonical_fail = {canonical(pair) for pair in raw_fail}
        assert not canonical_eq & canonical_fail
        canonical_mismatches = []
        for alpha in range(1, bound + 1):
            for beta in range(alpha, bound + 1):
                pair = (alpha, beta)
                wanted = ("equality" if pair in canonical_eq
                          else ("failure" if pair in canonical_fail else "strict"))
                delta = counts[alpha] * counts[beta] - counts[alpha + beta]
                actual = sign_name(delta)
                if wanted != actual:
                    canonical_mismatches.append(
                        (alpha, beta, wanted, actual, counts[alpha], counts[beta],
                         counts[alpha + beta], delta)
                    )

        first = ordered_mismatches[0] if ordered_mismatches else None
        if global_first is None and first is not None:
            global_first = (base,) + first
        print(f"  b^{base}: literal claimed equality={len(raw_eq)}, failure={len(raw_fail)}; "
              f"actual sign totals={actual_signs}")
        print(f"    literal falsely claimed rows={len(raw_claimed_wrong)}: {raw_claimed_wrong}")
        print(f"    out-of-order literal source entries={illegal}")
        print(f"    heading-domain classification mismatches={len(ordered_mismatches)}; "
              f"first={first if first is not None else 'none in the bounded search'}")
        print(f"    symmetry-canonicalized repair mismatches={len(canonical_mismatches)}; "
              f"first={canonical_mismatches[0] if canonical_mismatches else 'none in the bounded search'}")
        if canonical_mismatches and base == 5:
            print(f"    all canonicalized-repair mismatches={canonical_mismatches}")
    elapsed = perf_counter() - started
    print(f"  global first mismatch (base,alpha,beta,...): {global_first}")
    print(f"  elapsed_seconds: {elapsed:.6f}")
    return all_counts, elapsed


def independent_enumeration_check() -> float:
    started = perf_counter()
    families = []
    for k in range(1, 4):
        families.append((f"p^{k}", lambda n, k=k: denominations_power(k, n)))
    for base in range(2, 6):
        families.append((f"b^{base}", lambda n, base=base: denominations_mary(base, n)))

    checked = 0
    for name, allowed_at in families:
        allowed = allowed_at(ENUMERATION_BOUND)
        dp = coin_change(allowed, ENUMERATION_BOUND)
        for n in range(ENUMERATION_BOUND + 1):
            # Iterating actual partition objects is independent of the recurrence.
            sage_count = sum(1 for _ in Partitions(n, parts_in=allowed_at(n)))
            assert dp[n] == sage_count, (name, n, dp[n], sage_count)
            checked += 1
    elapsed = perf_counter() - started
    print("INDEPENDENT SMALL-OBJECT VALIDATION")
    print(f"  DP versus iteration of Partitions(n, parts_in=allowed), n=0..{ENUMERATION_BOUND}")
    print(f"  families: p^1,p^2,p^3,b^2,b^3,b^4,b^5; comparisons={checked}; mismatches=0")
    print("  max_slope=-1 was not used: it would require distinct parts.")
    print(f"  elapsed_seconds: {elapsed:.6f}")
    return elapsed


def source_examples() -> float:
    started = perf_counter()
    print("SOURCE n=4 EXAMPLES")
    for k in range(1, 7):
        parts = [list(part) for part in Partitions(4, parts_in=denominations_power(k, 4))]
        print(f"  p^{k}(4)={len(parts)}: {parts}")
    for base in range(2, 11):
        parts = [list(part) for part in Partitions(4, parts_in=denominations_mary(base, 4))]
        print(f"  b^{base}(4)={len(parts)}: {parts}")
    elapsed = perf_counter() - started
    print(f"  elapsed_seconds: {elapsed:.6f}")
    return elapsed


def logconcavity_threshold_audit() -> float:
    started = perf_counter()
    print("LOG-CONCAVITY THRESHOLD AUDIT")
    for k, claimed in ((2, 1041), (3, 15655)):
        end = claimed + LOG_MARGIN
        counts = coin_change(denominations_power(k, end + 1), end + 1)
        failures = []
        equalities = []
        for n in range(1, end + 1):
            delta = counts[n] * counts[n] - counts[n - 1] * counts[n + 1]
            if delta < 0:
                failures.append(n)
            elif delta == 0:
                equalities.append(n)
        at_claim = counts[claimed] ** 2 - counts[claimed - 1] * counts[claimed + 1]
        after_deltas = [
            counts[n] ** 2 - counts[n - 1] * counts[n + 1]
            for n in range(claimed + 1, end + 1)
        ]
        print(f"  k={k}: tested centers 1..{end}; failures={len(failures)}; "
              f"last_failure={failures[-1]}; claimed_N={claimed}")
        print(f"    delta_at_N={at_claim}; failures_on_N+1..end=0; "
              f"minimum_delta_after_N={min(after_deltas)}")
        print(f"    equality_centers={equalities}")
    elapsed = perf_counter() - started
    print(f"  elapsed_seconds: {elapsed:.6f}")
    return elapsed


def main() -> None:
    total_started = perf_counter()
    print("ENVIRONMENT")
    print(f"  sys.executable={sys.executable}")
    print(f"  expected_executable={EXPECTED_PYTHON}")
    print(f"  executable_matches={os.path.realpath(sys.executable) == os.path.realpath(EXPECTED_PYTHON)}")
    print(f"  Sage={sage_version}")
    print(f"  SAGEDOC_PYTHON={os.environ.get('SAGEDOC_PYTHON', '<unset>')}")
    audit_power_table()
    audit_mary_table()
    independent_enumeration_check()
    source_examples()
    logconcavity_threshold_audit()
    print(f"TOTAL elapsed_seconds: {perf_counter() - total_started:.6f}")


if __name__ == "__main__":
    main()
