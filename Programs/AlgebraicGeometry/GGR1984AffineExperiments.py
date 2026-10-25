#!/usr/bin/env python3
"""Exact affine point-ideal experiments for GGR 1984, pp. 1--5.

This is a bounded witness search over QQ, not a probabilistic or generic proof.
Every retained configuration is checked by exact Sage matrices and again by a
small independent Gaussian elimination implementation using Fraction.

Monomial order: recursively enumerate exponent tuples in increasing first
coordinate.  Thus a tuple (e0,...,en) encodes X0^e0*...*Xn^en.
"""

from fractions import Fraction
from hashlib import sha256
from math import comb
from pathlib import Path
from tempfile import gettempdir
import json
import platform
import random
import sys
import time

from sage.all import QQ, matrix
from sage.version import version as sage_version


N_RANGES = {2: range(4, 11), 3: range(5, 16)}
COORDINATE_BOUND = 9
MAX_ATTEMPTS = 50
SEED_BASE = 19_840_000
OUTPUT = (Path(gettempdir()) / "ggr1984-affine-experiment-results.json")


def compositions(length, degree):
    """Exponent tuples of fixed total, increasing in the first coordinate."""
    if length == 1:
        yield (degree,)
        return
    for first in range(degree + 1):
        for rest in compositions(length - 1, degree - first):
            yield (first,) + rest


def monomials(variable_count, degree):
    result = list(compositions(variable_count, degree))
    assert len(result) == comb(degree + variable_count - 1, variable_count - 1)
    return result


def sage_fraction(value):
    return Fraction(int(value.numerator()), int(value.denominator()))


def fraction_matrix(M):
    return [[sage_fraction(M[i, j]) for j in range(M.ncols())]
            for i in range(M.nrows())]


def independent_rank(rows):
    """Exact rank by standalone Fraction Gauss--Jordan elimination."""
    if not rows:
        return 0
    A = [[Fraction(x) for x in row] for row in rows]
    row_count = len(A)
    col_count = len(A[0])
    assert all(len(row) == col_count for row in A)
    pivot_row = 0
    for col in range(col_count):
        pivot = next((r for r in range(pivot_row, row_count)
                      if A[r][col] != 0), None)
        if pivot is None:
            continue
        A[pivot_row], A[pivot] = A[pivot], A[pivot_row]
        scale = A[pivot_row][col]
        A[pivot_row] = [x / scale for x in A[pivot_row]]
        for r in range(row_count):
            if r != pivot_row and A[r][col] != 0:
                scale = A[r][col]
                A[r] = [x - scale * y for x, y in zip(A[r], A[pivot_row])]
        pivot_row += 1
        if pivot_row == row_count:
            break
    return pivot_row


def independent_matmul(A, B):
    """Pure-Python exact matrix product; dimensions must be unambiguous."""
    if not A:
        return []
    inner = len(A[0])
    assert all(len(row) == inner for row in A)
    assert len(B) == inner
    if not B:
        return [[] for _ in A]
    cols = len(B[0])
    assert all(len(row) == cols for row in B)
    return [[sum((A[i][k] * B[k][j] for k in range(inner)), Fraction(0))
             for j in range(cols)] for i in range(len(A))]


def all_zero(A):
    return all(x == 0 for row in A for x in row)


def independent_contains_columns(container, candidates):
    """Check col(candidates) is contained in col(container) by ranks."""
    if not candidates:
        return True
    assert len(container) == len(candidates)
    joined = [left + right for left, right in zip(container, candidates)]
    return independent_rank(container) == independent_rank(joined)


def encode_rational(value):
    value = sage_fraction(value) if hasattr(value, "numerator") else Fraction(value)
    return value.numerator if value.denominator == 1 else f"{value.numerator}/{value.denominator}"


def encode_matrix(M):
    return [[encode_rational(M[i, j]) for j in range(M.ncols())]
            for i in range(M.nrows())]


def matrix_digest(M):
    payload = json.dumps(encode_matrix(M), separators=(",", ":"), sort_keys=False)
    return sha256(payload.encode()).hexdigest()


def matrix_record(M, include_entries=False):
    sage_rank = int(M.rank())
    independent = independent_rank(fraction_matrix(M))
    assert sage_rank == independent
    result = {
        "shape": [int(M.nrows()), int(M.ncols())],
        "rank": sage_rank,
        "independent_fraction_rank": independent,
        "entries_sha256": matrix_digest(M),
    }
    if include_entries:
        result["entries"] = encode_matrix(M)
    return result


def evaluation_matrix(points, n, degree):
    mons = monomials(n + 1, degree)
    E = matrix(QQ, [[QQ.prod(QQ(point[j]) ** exponent[j]
                              for j in range(n + 1))
                     for exponent in mons]
                    for point in points])
    return mons, E


def coordinate_multiplication(variable_count, degree, variable):
    source = monomials(variable_count, degree)
    target = monomials(variable_count, degree + 1)
    target_index = {exponent: i for i, exponent in enumerate(target)}
    M = matrix(QQ, len(target), len(source), 0)
    for col, exponent in enumerate(source):
        product = list(exponent)
        product[variable] += 1
        M[target_index[tuple(product)], col] = 1
    return M


def matrix_from_columns(nrows, columns):
    columns = list(columns)
    if not columns:
        return matrix(QQ, nrows, 0)
    return matrix(QQ, [list(column) for column in columns]).transpose()


def vertical_stack(blocks, source_columns):
    blocks = list(blocks)
    if not blocks:
        return matrix(QQ, 0, source_columns)
    result = blocks[0]
    for block in blocks[1:]:
        result = result.stack(block)
    return result


def ideal_kernel(points, n, degree):
    mons, E = evaluation_matrix(points, n, degree)
    # Sage returns basis vectors as rows.  Coefficient vectors are columns here.
    K = E.right_kernel_matrix().transpose()
    return mons, E, K


def project_to_S(K, full_monomials, n, degree):
    pure = monomials(n, degree)
    full_index = {exponent: i for i, exponent in enumerate(full_monomials)}
    rows = [full_index[(0,) + exponent] for exponent in pure]
    return pure, K.matrix_from_rows(rows)


def quotient_coordinate_matrix(J):
    # J has ideal coefficient vectors as columns.  These rows annihilate J,
    # and rank-nullity then certifies ker(Q)=col(J).
    return J.transpose().right_kernel_matrix()


def concise_diagnostics(record):
    return {
        "distinct": record["distinct"],
        "generic_position": record["generic_position"]["verified_all_degrees"],
        "shadow_rank": record["igc"]["shadow"]["rank"],
        "shadow_target": record["igc"]["shadow_rank_target"],
        "type": record["cmt"]["computed_type"],
        "type_expected": record["cmt"]["historical_type_value"],
        "all_checks": record["all_certificate_checks_passed"],
    }


def analyze_configuration(n, s, points):
    start = time.perf_counter()
    d = 0
    while comb(d + n, n) < s:
        d += 1
    assert d >= 2  # enforced by the selected ranges
    assert comb(d + n - 1, n) < s <= comb(d + n, n)
    threshold = s == comb(d + n, n)
    distinct = len(set(points)) == s and all(point[0] == 1 for point in points)

    degrees = {}
    raw = {}
    for degree in range(d + 2):
        mons, E, K = ideal_kernel(points, n, degree)
        expected_eval_rank = min(len(mons), s)
        eval_record = matrix_record(E)
        eval_record.update({
            "degree": degree,
            "monomial_count": len(mons),
            "expected_rank": expected_eval_rank,
            "rank_matches_generic_position": eval_record["rank"] == expected_eval_rank,
            "ideal_dimension": int(K.ncols()),
        })
        # Completeness and equations of the returned kernel basis are checked
        # independently, not inferred merely from Sage's kernel object.
        E_fraction = fraction_matrix(E)
        K_fraction = fraction_matrix(K)
        kernel_equation = all_zero(independent_matmul(E_fraction, K_fraction))
        kernel_rank = independent_rank(K_fraction)
        kernel_complete = (kernel_rank == K.ncols()
                           and K.ncols() == E.ncols() - eval_record["rank"])
        eval_record["kernel_equation_independent"] = kernel_equation
        eval_record["kernel_complete_independent"] = kernel_complete
        degrees[str(degree)] = eval_record
        raw[degree] = (mons, E, K)

    generic_finite = all(item["rank_matches_generic_position"]
                         for item in degrees.values())
    generic_all = generic_finite and degrees[str(d)]["rank"] == s

    mons_d, E_d, I_d = raw[d]
    mons_next, E_next, I_next = raw[d + 1]
    shadow_columns = []
    multiplication_records = []
    for variable in range(n + 1):
        multiplication = coordinate_multiplication(n + 1, d, variable)
        product_columns = multiplication * I_d
        shadow_columns.extend(product_columns.columns())
        multiplication_records.append({
            "variable": f"X{variable}",
            "matrix": matrix_record(multiplication),
        })
    shadow = matrix_from_columns(len(mons_next), shadow_columns)
    shadow_rank_target = min((n + 1) * I_d.ncols(), I_next.ncols())
    shadow_vanishes = all_zero(independent_matmul(
        fraction_matrix(E_next), fraction_matrix(shadow)))
    shadow_contained = independent_contains_columns(
        fraction_matrix(I_next), fraction_matrix(shadow))
    shadow_record = matrix_record(shadow, include_entries=True)
    assert shadow_record["rank"] == shadow_rank_target
    assert shadow_vanishes and shadow_contained

    # The source reports generation in degrees d,d+1 in the strict case.
    # At equality I_d=0 and generation begins in d+1.  The same dimension
    # subtraction is used only after checking this degree branch explicitly.
    generator_count = int(I_d.ncols() + I_next.ncols() - shadow_record["rank"])
    if threshold:
        historical_nu = comb(d + n, n - 1)
        generation_degrees = [d + 1]
    else:
        historical_nu = max(int(I_d.ncols()),
                            int(I_next.ncols() - n * I_d.ncols()))
        generation_degrees = [d, d + 1]
    assert generator_count == historical_nu

    # Compute every J_t through d+1 and every graded socle component through d.
    artinian = {}
    J_raw = {}
    Q_raw = {}
    for degree in range(d + 2):
        full_mons, _, I_t = raw[degree]
        pure_mons, J_t = project_to_S(I_t, full_mons, n, degree)
        Q_t = quotient_coordinate_matrix(J_t)
        J_rank = int(J_t.rank())
        b_dimension = len(pure_mons) - J_rank
        J_fraction = fraction_matrix(J_t)
        Q_fraction = fraction_matrix(Q_t)
        annihilation = all_zero(independent_matmul(Q_fraction, J_fraction))
        q_rank = independent_rank(Q_fraction)
        j_rank_independent = independent_rank(J_fraction)
        quotient_complete = (q_rank == b_dimension
                             and j_rank_independent == J_rank
                             and Q_t.ncols() == len(pure_mons))
        assert annihilation and quotient_complete
        artinian[str(degree)] = {
            "degree": degree,
            "S_dimension": len(pure_mons),
            "J_dimension": J_rank,
            "B_dimension": b_dimension,
            "J_projection": matrix_record(J_t),
            "quotient_coordinates": matrix_record(Q_t),
            "Q_times_J_zero_independent": annihilation,
            "quotient_kernel_equals_J_by_rank_nullity": quotient_complete,
        }
        J_raw[degree] = J_t
        Q_raw[degree] = Q_t

    # Computationally verify the top truncation used both for type and for the
    # no-higher-generator interpretation of the source theorem.
    assert artinian[str(d + 1)]["B_dimension"] == 0
    assert artinian[str(d + 1)]["J_dimension"] == comb(d + n, n - 1)

    socle_dimensions = {}
    socle_degree_records = {}
    for degree in range(d + 1):
        source_mons = monomials(n, degree)
        target_Q = Q_raw[degree + 1]
        blocks = []
        products = []
        for variable in range(n):
            multiplication = coordinate_multiplication(n, degree, variable)
            products.append(multiplication)
            blocks.append(target_Q * multiplication)
        socle_map = vertical_stack(blocks, len(source_mons))
        socle_kernel = socle_map.right_kernel_matrix().transpose()
        # The kernel in S_t contains J_t.  Quotienting it by J_t gives Soc(B)_t.
        socle_dimension = int(socle_kernel.ncols() - J_raw[degree].rank())
        assert socle_dimension >= 0
        map_equation = all_zero(independent_matmul(
            fraction_matrix(socle_map), fraction_matrix(socle_kernel)))
        kernel_complete = (independent_rank(fraction_matrix(socle_kernel))
                           == socle_map.ncols() - socle_map.rank())
        product_containment = True
        for multiplication in products:
            product_containment &= independent_contains_columns(
                fraction_matrix(J_raw[degree + 1]),
                fraction_matrix(multiplication * socle_kernel))
        assert map_equation and kernel_complete and product_containment
        socle_dimensions[str(degree)] = socle_dimension
        socle_degree_records[str(degree)] = {
            "degree": degree,
            "stacked_all_variables_map": matrix_record(
                socle_map, include_entries=(degree == d - 1)),
            "kernel_in_S_basis": matrix_record(
                socle_kernel, include_entries=(degree == d - 1)),
            "J_dimension_subtracted": int(J_raw[degree].rank()),
            "socle_dimension_in_B": socle_dimension,
            "kernel_equation_independent": map_equation,
            "kernel_complete_independent": kernel_complete,
            "every_Xi_product_in_J_independent": product_containment,
        }

    h = s - comb(d + n - 1, n)
    assert artinian[str(d)]["B_dimension"] == h
    degree_previous_dimension = comb(d + n - 2, n - 1)
    expected_previous_socle = max(0, degree_previous_dimension - n * h)
    expected_type_formula = max(h, h + degree_previous_dimension - n * h)
    computed_type = sum(socle_dimensions.values())
    assert socle_dimensions[str(d)] == h
    assert socle_dimensions[str(d - 1)] == expected_previous_socle
    assert all(value == 0 for degree, value in socle_dimensions.items()
               if int(degree) < d - 1)
    assert computed_type == expected_type_formula
    if threshold:
        historical_type = comb(d + n - 1, n - 1)
        assert computed_type == historical_type
    else:
        historical_type = expected_type_formula

    all_checks = (
        distinct and generic_all and shadow_record["rank"] == shadow_rank_target
        and shadow_vanishes and shadow_contained
        and generator_count == historical_nu
        and computed_type == historical_type
        and all(item["kernel_equation_independent"]
                and item["kernel_complete_independent"]
                for item in degrees.values())
        and all(item["Q_times_J_zero_independent"]
                and item["quotient_kernel_equals_J_by_rank_nullity"]
                for item in artinian.values())
        and all(item["kernel_equation_independent"]
                and item["kernel_complete_independent"]
                and item["every_Xi_product_in_J_independent"]
                for item in socle_degree_records.values())
    )
    assert all_checks

    result = {
        "n": n,
        "s": s,
        "d": d,
        "least_degree_inequality": {
            "previous": comb(d + n - 1, n),
            "s": s,
            "current": comb(d + n, n),
            "verified": comb(d + n - 1, n) < s <= comb(d + n, n),
        },
        "equality_threshold": threshold,
        "points_projective_affine_chart": [list(point) for point in points],
        "distinct": distinct,
        "X0_nonzerodivisor_reason": "X0 evaluates to 1 at every reduced point",
        "monomial_order": "recursive exponent tuples, increasing first coordinate",
        "monomial_bases": {
            f"R_{degree}": [list(exponent) for exponent in raw[degree][0]]
            for degree in range(d + 2)
        } | {
            f"S_{degree}": [list(exponent) for exponent in monomials(n, degree)]
            for degree in range(d + 2)
        },
        "generic_position": {
            "degree_checks": degrees,
            "checked_degrees": list(range(d + 2)),
            "all_listed_degree_ranks_match": generic_finite,
            "stabilization_argument": (
                "rank(E_d)=s. For every t>=d, multiplying degree-d interpolation "
                "forms by X0^(t-d) leaves all evaluations unchanged because X0(P)=1; "
                "hence E_t remains surjective. The explicit checks 0..d+1 therefore "
                "prove the Hilbert-function condition in every degree for this witness."
            ),
            "verified_all_degrees": generic_all,
        },
        "igc": {
            "I_d_dimension": int(I_d.ncols()),
            "I_d_basis_columns": matrix_record(I_d, include_entries=True),
            "I_d_equation": "E_d * I_d_basis = 0",
            "I_d_plus_1_dimension": int(I_next.ncols()),
            "coordinate_multiplications": multiplication_records,
            "shadow": shadow_record,
            "shadow_equation_independent": shadow_vanishes,
            "shadow_contained_in_I_d_plus_1_independent": shadow_contained,
            "shadow_rank_target": int(shadow_rank_target),
            "shadow_maximal_rank_verified": shadow_record["rank"] == shadow_rank_target,
            "valid_generation_degrees_from_source": generation_degrees,
            "generator_count_dimension_subtraction": generator_count,
            "historical_nu_value": historical_nu,
            "historical_nu_matches": generator_count == historical_nu,
        },
        "cmt": {
            "h_dim_B_d": h,
            "artinian_graded_pieces": artinian,
            "J_d_basis_columns": matrix_record(J_raw[d], include_entries=True),
            "B_d_quotient_coordinates": matrix_record(Q_raw[d], include_entries=True),
            "B_d_plus_1_zero_verified": artinian[str(d + 1)]["B_dimension"] == 0,
            "socle_by_degree": socle_degree_records,
            "degree_d_minus_1_source_dimension": degree_previous_dimension,
            "degree_d_minus_1_socle_dimension": socle_dimensions[str(d - 1)],
            "degree_d_minus_1_socle_expected": expected_previous_socle,
            "B_d_socle_dimension": socle_dimensions[str(d)],
            "computed_type": computed_type,
            "expected_type_formula": expected_type_formula,
            "historical_type_value": historical_type,
            "type_matches": computed_type == historical_type,
        },
        "all_certificate_checks_passed": all_checks,
        "elapsed_seconds": time.perf_counter() - start,
    }
    return result


def candidate_points(n, s, rng):
    affine = []
    draws = 0
    while len(affine) < s:
        draws += 1
        candidate = tuple(rng.randint(-COORDINATE_BOUND, COORDINATE_BOUND)
                          for _ in range(n))
        if candidate not in affine:
            affine.append(candidate)
    return [(1,) + candidate for candidate in affine], draws


def main():
    total_start = time.perf_counter()
    cases = []
    total_attempts = 0
    total_failures = 0
    for n, s_values in N_RANGES.items():
        for s in s_values:
            seed = SEED_BASE + 100 * n + s
            rng = random.Random(seed)
            attempts = []
            retained = None
            retained_draws = None
            for attempt_number in range(1, MAX_ATTEMPTS + 1):
                points, draws = candidate_points(n, s, rng)
                total_attempts += 1
                try:
                    record = analyze_configuration(n, s, points)
                    diagnostics = concise_diagnostics(record)
                    success = diagnostics["all_checks"]
                    error = None
                except AssertionError as exc:
                    # Search failures are retained. Unexpected exceptions are not
                    # suppressed; an AssertionError denotes a failed exact target.
                    record = None
                    diagnostics = None
                    success = False
                    error = f"exact target assertion failed: {exc}"
                attempts.append({
                    "attempt": attempt_number,
                    "draws_including_duplicate_rejections": draws,
                    "points": [list(point) for point in points],
                    "success": success,
                    "diagnostics": diagnostics,
                    "failure": error,
                })
                if success:
                    retained = record
                    retained_draws = draws
                    break
                total_failures += 1
            if retained is None:
                raise RuntimeError(f"bounded search exhausted for n={n}, s={s}")
            retained["search"] = {
                "generator": "Python random.Random(seed).randint(-9,9), reject duplicates",
                "seed": seed,
                "coordinate_bound": COORDINATE_BOUND,
                "maximum_attempts": MAX_ATTEMPTS,
                "attempt_count": len(attempts),
                "failure_count": sum(not item["success"] for item in attempts),
                "retained_attempt": len(attempts),
                "retained_draws_including_duplicate_rejections": retained_draws,
                "all_attempts": attempts,
            }
            cases.append(retained)

    result = {
        "title": "Exact rational witnesses for GGR 1984 IGC/CMT ranks",
        "source_scope": (
            "A. Geramita, D. Gregory, L. Roberts, Monomial ideals and points "
            "in projective space, Rend. Sem. Mat. Univ. Politec. Torino 42(2) "
            "(1984), pp. 1-5, especially (1.1)-(1.6)."
        ),
        "status": (
            "Exact bounded witness computations over QQ. Each retained point set "
            "proves only its own generic-s-position Hilbert function and rank/type "
            "equalities. No universal theorem, openness argument, present-day status, "
            "or claim about every configuration is inferred."
        ),
        "software": {
            "interpreter": sys.executable,
            "python": sys.version,
            "sage": sage_version,
            "platform": platform.platform(),
            "exact_field": "Rational Field (QQ)",
            "independent_checker": "stdlib fractions.Fraction Gauss-Jordan elimination",
        },
        "commands": {
            "documentation": (
                "SAGEDOC_PYTHON=/opt/sage-10.9/bin/python sagedoc matrix "
                "> /tmp/ggr1984-affine-sagedoc.json"
            ),
            "experiment": (
                "/opt/sage-10.9/bin/python "
                "Programs/AlgebraicGeometry/GGR1984AffineExperiments.py "
                "> /tmp/ggr1984-affine-experiment.log 2>&1"
            ),
        },
        "bounds": {
            "n_to_s_inclusive": {"2": [4, 10], "3": [5, 15]},
            "requirements": "s>n and d>=2",
            "coordinate_box": [-COORDINATE_BOUND, COORDINATE_BOUND],
            "maximum_attempts_per_case": MAX_ATTEMPTS,
            "degrees_materialized": "0 through d+1 inclusive",
        },
        "orientation": (
            "Evaluation matrices have points as rows and monomials as columns; "
            "coefficient/kernel vectors are columns. Multiplication matrices have "
            "target monomials as rows and source monomials as columns."
        ),
        "case_count": len(cases),
        "total_attempts": total_attempts,
        "total_failures": total_failures,
        "all_cases_passed": all(case["all_certificate_checks_passed"] for case in cases),
        "cases": cases,
        "elapsed_seconds": time.perf_counter() - total_start,
    }
    OUTPUT.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({
        "software": result["software"],
        "bounds": result["bounds"],
        "case_count": result["case_count"],
        "total_attempts": total_attempts,
        "total_failures": total_failures,
        "all_cases_passed": result["all_cases_passed"],
        "case_summaries": [
            {
                "n": case["n"], "s": case["s"], "d": case["d"],
                "threshold": case["equality_threshold"],
                "shadow_rank": case["igc"]["shadow"]["rank"],
                "shadow_target": case["igc"]["shadow_rank_target"],
                "nu": case["igc"]["generator_count_dimension_subtraction"],
                "type": case["cmt"]["computed_type"],
                "type_expected": case["cmt"]["historical_type_value"],
                "attempts": case["search"]["attempt_count"],
                "elapsed_seconds": case["elapsed_seconds"],
            } for case in cases
        ],
        "elapsed_seconds": result["elapsed_seconds"],
        "result_file": str(OUTPUT),
    }, indent=2))


if __name__ == "__main__":
    main()
