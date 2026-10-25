#!/opt/sage-10.9/bin/python
"""Exact finite audit of the conjectural fields in OEIS A211480.

Run from the repository root:

    /opt/sage-10.9/bin/python \
      Proofs/Sorry/Mining/Enumerative/A211480Experiments.py

The source is the canonical OEIS internal record, revision 44, whose corrected
OEIS offset is 0,2.  This program deliberately tests the printed conjectures
as written before testing any shifted repair.  Mathematical computations use
only exact integers and Sage rationals.  It writes no files.
"""

from __future__ import annotations

import platform
import sys
from time import perf_counter

import sage.version
from sage.all import PolynomialRing, PowerSeriesRing, QQ

N_MIN = 0
N_MAX = 100
GF_PRECISION = N_MAX + 3

# Every term printed in the canonical %S, %T, and %U fields, in order.  With
# the corrected offset, these are a(0),...,a(46).
SOURCE_TERMS = [
    0, 3, 8, 16, 27, 40, 56, 75, 96, 120,
    147, 176, 208, 243, 280, 320, 363, 408, 456, 507,
    560, 616, 675, 736, 800, 867, 936, 1008, 1083, 1160,
    1240, 1323, 1408, 1496, 1587, 1680, 1776, 1875, 1976, 2080,
    2187, 2296, 2408, 2523, 2640, 2760, 2883,
]


def signed_solutions(n: int) -> list[tuple[int, int, int]]:
    """Enumerate the source's ordered signed triples (w,x,y).

    We independently range over x and y and solve w=1-2*x-3*y.  The bound
    check on w is exactly the remaining source condition.  No permutation
    quotient or nonnegativity restriction is imposed.
    """
    return [
        (1 - 2 * x - 3 * y, x, y)
        for x in range(-n, n + 1)
        for y in range(-n, n + 1)
        if -n <= 1 - 2 * x - 3 * y <= n
    ]


def positive_nondecreasing_three_partitions(total: int) -> list[tuple[int, int, int]]:
    """Enumerate unordered partitions of total into exactly 3 positive parts."""
    objects: list[tuple[int, int, int]] = []
    for a in range(1, total // 3 + 1):
        for b in range(a, (total - a) // 2 + 1):
            c = total - a - b
            if b <= c:  # redundant with the upper bound, kept as a predicate audit
                objects.append((a, b, c))
    return objects


def corrected_floor(n: int) -> int:
    """Reader-shifted comparison value; not a literal OEIS formula."""
    return (2 * n + 1) ** 2 // 3


def etienne_first_printed_expression(n: int) -> int:
    """The first expression in Etienne's compound %F conjecture, unchanged."""
    q = n // 3
    numerator = (
        8 * q * (2 * n - 3 * q - 1)
        + 3 * (1 - (-1) ** (n + 2 - ((n + 2) // 3)))
    )
    if numerator % 2 != 0:
        raise AssertionError(f"Etienne numerator is not even at n={n}: {numerator}")
    return numerator // 2


def etienne_second_printed_expression(n: int) -> int:
    """The final floor expression in Etienne's compound %F conjecture."""
    return (2 * n - 1) ** 2 // 3


def first_mismatch(left: list[int], right: list[int]) -> tuple[int, int, int] | None:
    if len(left) != len(right):
        raise ValueError("first_mismatch requires lists of equal length")
    return next(
        ((n, left[n], right[n]) for n in range(len(left)) if left[n] != right[n]),
        None,
    )


def fatal(message: str) -> None:
    print(f"FATAL: {message}", file=sys.stderr)
    raise SystemExit(1)


def main() -> None:
    started = perf_counter()
    print("OEIS A211480 conjectural-field audit")
    print("command=/opt/sage-10.9/bin/python Proofs/Sorry/Mining/Enumerative/A211480Experiments.py")
    print(f"sys.executable={sys.executable}")
    print(f"python={sys.version.replace(chr(10), ' ')}")
    print(f"sage={sage.version.version}")
    print(f"platform={platform.platform()}")
    print(f"n_range={N_MIN}..{N_MAX}")
    print("oeis_offset=0,2")
    print("arithmetic=exact Python integers, Sage rational functions, and rational formal power series")

    print("\n[hand objects]")
    triples_0 = signed_solutions(0)
    triples_1 = signed_solutions(1)
    partitions_2 = positive_nondecreasing_three_partitions(2)
    partitions_6 = positive_nondecreasing_three_partitions(6)
    print(f"n=0 signed_solutions={triples_0}")
    print(f"n=0 positive_nondecreasing_partitions_of_2={partitions_2}")
    print(f"n=1 signed_solutions={triples_1}")
    print(f"n=1 positive_nondecreasing_partitions_of_6={partitions_6}")
    if triples_0 or partitions_2:
        fatal("the n=0 empty-object hand check failed")
    if triples_1 != [(0, -1, 1), (1, 0, 0), (-1, 1, 0)]:
        fatal("the n=1 signed-solution hand check failed")
    if partitions_6 != [(1, 1, 4), (1, 2, 3), (2, 2, 2)]:
        fatal("the partitions-of-6 hand check failed")

    print("\n[independent combinatorial enumerations]")
    t0 = perf_counter()
    signed_counts = [len(signed_solutions(n)) for n in range(N_MAX + 1)]
    partition_counts = [
        len(positive_nondecreasing_three_partitions(4 * n + 2))
        for n in range(N_MAX + 1)
    ]
    shifted_floor_counts = [corrected_floor(n) for n in range(N_MAX + 1)]
    enumeration_elapsed = perf_counter() - t0
    beck_mismatches = [
        (n, signed_counts[n], partition_counts[n])
        for n in range(N_MAX + 1)
        if signed_counts[n] != partition_counts[n]
    ]
    corrected_floor_mismatches = [
        (n, signed_counts[n], shifted_floor_counts[n])
        for n in range(N_MAX + 1)
        if signed_counts[n] != shifted_floor_counts[n]
    ]
    print(f"first_12_signed_counts={signed_counts[:12]}")
    print(f"beck_partition_mismatches={beck_mismatches or 'none'}")
    print(f"corrected_floor_mismatches={corrected_floor_mismatches or 'none'}")
    print(f"enumeration_elapsed_seconds={enumeration_elapsed:.6f}")
    if beck_mismatches:
        fatal("Beck count equality failed in the executed range")
    if corrected_floor_mismatches:
        fatal("corrected floor comparison failed in the executed range")

    print("\n[all canonical source terms]")
    source_term_mismatches = [
        (n, SOURCE_TERMS[n], signed_counts[n])
        for n in range(len(SOURCE_TERMS))
        if SOURCE_TERMS[n] != signed_counts[n]
    ]
    print(f"source_terms_a0_through_a46={SOURCE_TERMS}")
    print(f"source_term_mismatches={source_term_mismatches or 'none'}")
    if source_term_mismatches:
        fatal("enumeration disagrees with a listed canonical source term")

    print("\n[Barker printed rational generating function]")
    t0 = perf_counter()
    polynomial_ring = PolynomialRing(QQ, "x")
    rational_function_field = polynomial_ring.fraction_field()
    polynomial_x = polynomial_ring.gen()
    # Construct the literal quotient first as an exact rational function.
    source_gf_rational = rational_function_field(
        polynomial_x**2 * (3 + 2 * polynomial_x + 3 * polynomial_x**2)
        / ((1 - polynomial_x) ** 3 * (1 + polynomial_x + polynomial_x**2))
    )
    # Only the coefficient query is truncated, at explicit precision 103.
    series_ring = PowerSeriesRing(QQ, "x", default_prec=GF_PRECISION)
    source_gf = series_ring(source_gf_rational)
    print(f"printed_gf_exact_parent={source_gf_rational.parent()}")
    gf_coefficients = [source_gf[n] for n in range(GF_PRECISION)]
    if any(coefficient.denominator() != 1 for coefficient in gf_coefficients):
        fatal("the printed generating function produced a nonintegral coefficient")
    gf_integer_coefficients = [int(coefficient) for coefficient in gf_coefficients]
    gf_vs_source_first = first_mismatch(
        gf_integer_coefficients[: N_MAX + 1], signed_counts
    )
    gf_shift_mismatches = [
        (n, gf_integer_coefficients[n + 1], signed_counts[n])
        for n in range(N_MAX + 1)
        if gf_integer_coefficients[n + 1] != signed_counts[n]
    ]
    corrected_gf_rational = source_gf_rational / rational_function_field(polynomial_x)
    corrected_gf = series_ring(corrected_gf_rational)
    corrected_gf_mismatches = [
        (n, int(corrected_gf[n]), signed_counts[n])
        for n in range(N_MAX + 1)
        if corrected_gf[n] != signed_counts[n]
    ]
    gf_elapsed = perf_counter() - t0
    print(f"printed_gf_coefficients_x0_through_x11={gf_integer_coefficients[:12]}")
    print(f"printed_gf_vs_corrected_offset_first_mismatch={gf_vs_source_first}")
    print(f"printed_gf_shift_check_coeff_x_n_plus_1_vs_a_n={gf_shift_mismatches or 'none'}")
    print(f"reader_shifted_x_not_x_squared_gf_mismatches={corrected_gf_mismatches or 'none'}")
    print(f"gf_elapsed_seconds={gf_elapsed:.6f}")
    expected_first_gf_mismatch = (1, 0, 3)
    if gf_vs_source_first != expected_first_gf_mismatch:
        fatal(f"unexpected first GF mismatch: expected {expected_first_gf_mismatch}")
    if gf_shift_mismatches or corrected_gf_mismatches:
        fatal("the diagnosed one-place generating-function shift did not hold")

    print("\n[Barker printed recurrence]")
    recurrence_failures = []
    for n in range(5, N_MAX + 1):
        rhs = (
            2 * signed_counts[n - 1]
            - signed_counts[n - 2]
            + signed_counts[n - 3]
            - 2 * signed_counts[n - 4]
            + signed_counts[n - 5]
        )
        if signed_counts[n] != rhs:
            recurrence_failures.append((n, signed_counts[n], rhs))
    print("recurrence_legal_test_range=5..100")
    print(f"recurrence_failures={recurrence_failures or 'none'}")
    if recurrence_failures:
        fatal("the printed recurrence failed in its conjectured executed range")

    print("\n[Etienne compound printed formula]")
    etienne_first = [etienne_first_printed_expression(n) for n in range(N_MAX + 1)]
    etienne_second = [etienne_second_printed_expression(n) for n in range(N_MAX + 1)]
    first_vs_source = first_mismatch(etienne_first, signed_counts)
    second_vs_source = first_mismatch(etienne_second, signed_counts)
    equality_mismatches = [
        (n, etienne_first[n], etienne_second[n])
        for n in range(N_MAX + 1)
        if etienne_first[n] != etienne_second[n]
    ]
    first_shift_mismatches = [
        (n, etienne_first[n], signed_counts[n - 1])
        for n in range(1, N_MAX + 1)
        if etienne_first[n] != signed_counts[n - 1]
    ]
    second_shift_mismatches = [
        (n, etienne_second[n], signed_counts[n - 1])
        for n in range(1, N_MAX + 1)
        if etienne_second[n] != signed_counts[n - 1]
    ]
    print(f"etienne_first_values_n0_through_n11={etienne_first[:12]}")
    print(f"etienne_second_values_n0_through_n11={etienne_second[:12]}")
    print(f"etienne_first_vs_corrected_a_first_mismatch={first_vs_source}")
    print(f"etienne_second_vs_corrected_a_first_mismatch={second_vs_source}")
    print(f"etienne_two_printed_expressions_mismatches={equality_mismatches or 'none'}")
    print(f"etienne_first_shift_check_E1_n_vs_a_n_minus_1={first_shift_mismatches or 'none'}")
    print(f"etienne_second_shift_check_E2_n_vs_a_n_minus_1={second_shift_mismatches or 'none'}")
    expected_first_etienne_mismatch = (1, 0, 3)
    if first_vs_source != expected_first_etienne_mismatch:
        fatal("unexpected first mismatch in Etienne's first expression")
    if second_vs_source != expected_first_etienne_mismatch:
        fatal("unexpected first mismatch in Etienne's floor expression")
    if equality_mismatches or first_shift_mismatches or second_shift_mismatches:
        fatal("the diagnosed one-place Etienne shift did not hold")

    print("\n[diagnostics]")
    print("smallest_search_order=increasing n from 0 through 100")
    print("mathematical_floats_used=no")
    print("hurt_comment_tested=no (context, not marked conjectural)")
    print("etienne_list_of_triples_comment_tested=no (context, not marked conjectural)")
    print(f"total_elapsed_seconds={perf_counter() - started:.6f}")
    print("scope=finite checks only; no universal equality is proved")
    print("status=PASS_WITH_LITERAL_SOURCE_COUNTEREXAMPLES")


if __name__ == "__main__":
    main()
