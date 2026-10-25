#!/usr/bin/env python3
"""Exact finite-projective experiments for GGR 1984.

This program is deliberately bounded.  It constructs homogeneous evaluation
matrices, their actual kernels, coordinate-multiplication shadows, Artinian
reductions, and simultaneous all-variable socle kernels.  Sage ranks are checked
by a separate Gauss--Jordan implementation.  The computations certify only the
listed configurations; they do not prove a universal or generic theorem.

Monomials are exponent tuples in increasing first coordinate.  Evaluation
matrices have points as rows and monomials as columns.  Coefficient vectors and
ideal bases are columns.  Multiplication matrices have target monomials as rows.
"""

from hashlib import sha256
from itertools import product
from math import comb
from pathlib import Path
from tempfile import gettempdir
import json
import platform
import sys
import time

from sage.all import FractionField, GF, PolynomialRing, matrix
from sage.version import version as sage_version


OUTPUT = (Path(gettempdir()) / "ggr1984-projective-experiment-results.json")
DEGREE_BOUND = 5


def compositions(length, degree):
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


def rows_of(M):
    return [[M[i, j] for j in range(M.ncols())] for i in range(M.nrows())]


def independent_rank(rows):
    """Exact Gauss--Jordan rank, separate from Sage's matrix rank routine."""
    if not rows:
        return 0
    A = [list(row) for row in rows]
    column_count = len(A[0])
    assert all(len(row) == column_count for row in A)
    pivot_row = 0
    for column in range(column_count):
        pivot = next((r for r in range(pivot_row, len(A))
                      if A[r][column] != 0), None)
        if pivot is None:
            continue
        A[pivot_row], A[pivot] = A[pivot], A[pivot_row]
        pivot_value = A[pivot_row][column]
        A[pivot_row] = [x / pivot_value for x in A[pivot_row]]
        for r in range(len(A)):
            if r != pivot_row and A[r][column] != 0:
                scale = A[r][column]
                A[r] = [x - scale * y for x, y in zip(A[r], A[pivot_row])]
        pivot_row += 1
        if pivot_row == len(A):
            break
    return pivot_row


def encode_element(x):
    return str(x)


def encode_matrix(M):
    return [[encode_element(M[i, j]) for j in range(M.ncols())]
            for i in range(M.nrows())]


def matrix_record(M, entries=False):
    sage_rank = int(M.rank())
    check_rank = independent_rank(rows_of(M))
    assert sage_rank == check_rank
    encoded = encode_matrix(M)
    record = {
        "shape": [int(M.nrows()), int(M.ncols())],
        "rank": sage_rank,
        "independent_gauss_jordan_rank": check_rank,
        "entries_sha256": sha256(json.dumps(encoded, separators=(",", ":")).encode()).hexdigest(),
    }
    if entries:
        record["entries"] = encoded
    return record


def matrix_from_columns(field, row_count, columns):
    columns = list(columns)
    if not columns:
        return matrix(field, row_count, 0)
    return matrix(field, [list(column) for column in columns]).transpose()


def join_columns(A, B):
    assert A.nrows() == B.nrows()
    return matrix_from_columns(A.base_ring(), A.nrows(), list(A.columns()) + list(B.columns()))


def independently_contains(container, candidates):
    if candidates.ncols() == 0:
        return True
    assert container.nrows() == candidates.nrows()
    return (independent_rank(rows_of(container)) ==
            independent_rank(rows_of(join_columns(container, candidates))))


def all_zero(M):
    return all(M[i, j] == 0 for i in range(M.nrows()) for j in range(M.ncols()))


def evaluation_matrix(field, points, variable_count, degree):
    basis = monomials(variable_count, degree)
    E = matrix(field, [[field.prod(point[j] ** exponent[j]
                                  for j in range(variable_count))
                        for exponent in basis]
                       for point in points])
    return basis, E


def coordinate_multiplication(field, variable_count, degree, variable):
    source = monomials(variable_count, degree)
    target = monomials(variable_count, degree + 1)
    target_index = {exponent: i for i, exponent in enumerate(target)}
    M = matrix(field, len(target), len(source), 0)
    for column, exponent in enumerate(source):
        image = list(exponent)
        image[variable] += 1
        M[target_index[tuple(image)], column] = 1
    return M


def vertical_stack(blocks, field, column_count):
    blocks = list(blocks)
    if not blocks:
        return matrix(field, 0, column_count)
    result = blocks[0]
    for block in blocks[1:]:
        result = result.stack(block)
    return result


def quotient_coordinates(W):
    """Rows annihilating col(W), with kernel equal to col(W) by rank-nullity."""
    return W.transpose().right_kernel_matrix()


def least_cutoff(n, s):
    d = 0
    while comb(d + n, n) < s:
        d += 1
    return d


def analyze_homogeneous(label, field, points, n, degree_bound=DEGREE_BOUND,
                        reduction_variable=None):
    """Analyze actual evaluation ideals and, when regular, their reduction."""
    started = time.perf_counter()
    variable_count = n + 1
    s = len(points)
    d = least_cutoff(n, s)
    assert degree_bound >= d + 1

    raw = {}
    degree_records = {}
    for degree in range(degree_bound + 1):
        basis, E = evaluation_matrix(field, points, variable_count, degree)
        I = E.right_kernel_matrix().transpose()
        equation = all_zero(E * I)
        complete = (independent_rank(rows_of(I)) == I.ncols()
                    and I.ncols() == E.ncols() - independent_rank(rows_of(E)))
        assert equation and complete
        raw[degree] = {"basis": basis, "E": E, "I": I}
        degree_records[str(degree)] = {
            "degree": degree,
            "monomial_basis": [list(e) for e in basis],
            "evaluation": matrix_record(E, entries=(label == "P1(F2)-homogeneous")),
            "hilbert_function": int(E.rank()),
            "expected_generic_hilbert_function": min(len(basis), s),
            "rank_matches_generic_position": int(E.rank()) == min(len(basis), s),
            "ideal_dimension": int(I.ncols()),
            "kernel_basis": matrix_record(I, entries=(degree in (d, d + 1))),
            "evaluation_times_kernel_zero": equation,
            "kernel_complete_by_independent_rank_nullity": complete,
        }

    # Once degree d evaluation is onto, point-by-point multiplication by any
    # coordinate nonzero at that point propagates onto-ness to every later degree.
    lower_degrees_match = all(degree_records[str(t)]["rank_matches_generic_position"]
                              for t in range(d + 1))
    onto_at_d = degree_records[str(d)]["hilbert_function"] == s
    generic_all_degrees = lower_degrees_match and onto_at_d

    shadows = {}
    generator_quotients = {}
    for degree in range(degree_bound):
        I_t = raw[degree]["I"]
        I_next = raw[degree + 1]["I"]
        products = []
        multiplication_records = []
        for variable in range(variable_count):
            M = coordinate_multiplication(field, variable_count, degree, variable)
            P = M * I_t
            products.extend(P.columns())
            multiplication_records.append({
                "variable": f"X{variable}",
                "matrix": matrix_record(M),
                "product_basis": matrix_record(P),
            })
        shadow = matrix_from_columns(field, len(raw[degree + 1]["basis"]), products)
        vanishes = all_zero(raw[degree + 1]["E"] * shadow)
        contained = independently_contains(I_next, shadow)
        assert vanishes and contained
        shadow_rank = int(shadow.rank())
        quotient_dimension = int(I_next.ncols() - shadow_rank)
        shadows[str(degree)] = {
            "from_degree": degree,
            "coordinate_multiplications": multiplication_records,
            "shadow": matrix_record(shadow, entries=(degree == d)),
            "shadow_evaluates_to_zero": vanishes,
            "shadow_contained_in_next_ideal_independent": contained,
            "next_ideal_dimension": int(I_next.ncols()),
            "new_generator_quotient_dimension": quotient_dimension,
        }
        generator_quotients[str(degree + 1)] = quotient_dimension

    generator_count = int(raw[d]["I"].ncols() + generator_quotients[str(d + 1)])
    threshold = s == comb(d + n, n)
    if threshold:
        historical_nu = comb(d + n, n - 1)
    else:
        historical_nu = max(int(raw[d]["I"].ncols()),
                            int(raw[d + 1]["I"].ncols() - n * raw[d]["I"].ncols()))

    reduction = None
    if reduction_variable is not None:
        assert all(point[reduction_variable] != 0 for point in points)
        relations = {}
        quotient_maps = {}
        pieces = {}
        for degree in range(degree_bound + 1):
            I_t = raw[degree]["I"]
            columns = list(I_t.columns())
            if degree > 0:
                Mx = coordinate_multiplication(
                    field, variable_count, degree - 1, reduction_variable)
                columns += list(Mx.columns())
            W = matrix_from_columns(field, len(raw[degree]["basis"]), columns)
            Q = quotient_coordinates(W)
            W_rank = int(W.rank())
            quotient_dimension = len(raw[degree]["basis"]) - W_rank
            annihilates = all_zero(Q * W)
            kernel_correct = (independent_rank(rows_of(Q)) == quotient_dimension
                              and Q.ncols() == len(raw[degree]["basis"]))
            assert annihilates and kernel_correct
            relations[degree] = W
            quotient_maps[degree] = Q
            pieces[str(degree)] = {
                "degree": degree,
                "reduction_relation_space": matrix_record(W, entries=(degree in (d - 1, d))),
                "quotient_coordinate_map": matrix_record(Q, entries=(degree in (d - 1, d))),
                "reduction_dimension": quotient_dimension,
                "Q_times_relations_zero": annihilates,
                "quotient_kernel_equals_relations_by_independent_rank_nullity": kernel_correct,
            }

        socles = {}
        for degree in range(degree_bound):
            blocks = []
            multiplications = []
            for variable in range(variable_count):
                M = coordinate_multiplication(field, variable_count, degree, variable)
                multiplications.append(M)
                blocks.append(quotient_maps[degree + 1] * M)
            simultaneous_map = vertical_stack(blocks, field, len(raw[degree]["basis"]))
            kernel = simultaneous_map.right_kernel_matrix().transpose()
            relation_rank = int(relations[degree].rank())
            socle_dimension = int(kernel.ncols() - relation_rank)
            relation_in_kernel = independently_contains(kernel, relations[degree])
            equation = all_zero(simultaneous_map * kernel)
            kernel_complete = (independent_rank(rows_of(kernel)) ==
                               simultaneous_map.ncols() - independent_rank(rows_of(simultaneous_map)))
            every_product_in_next_relations = all(
                independently_contains(relations[degree + 1], M * kernel)
                for M in multiplications)
            assert socle_dimension >= 0
            assert relation_in_kernel and equation and kernel_complete
            assert every_product_in_next_relations
            socles[str(degree)] = {
                "degree": degree,
                "stacked_all_variable_product_map": matrix_record(
                    simultaneous_map, entries=(degree == d - 1)),
                "kernel_in_ambient_forms": matrix_record(
                    kernel, entries=(degree in (d - 1, d))),
                "reduction_relation_dimension_subtracted": relation_rank,
                "socle_dimension_in_reduction": socle_dimension,
                "relations_contained_in_kernel_independent": relation_in_kernel,
                "kernel_equation_zero": equation,
                "kernel_complete_independent": kernel_complete,
                "every_variable_product_in_next_relations_independent": every_product_in_next_relations,
            }

        point_type = pieces[str(d)]["reduction_dimension"] + socles[str(d - 1)]["socle_dimension_in_reduction"]
        h = s - comb(d + n - 1, n)
        if threshold:
            expected_type = comb(d + n - 1, n - 1)
        else:
            expected_type = h + max(0, comb(d + n - 2, n - 1) - n * h)
        reduction = {
            "regular_linear_form": f"X{reduction_variable}",
            "regularity_checked_by_nonzero_evaluation_at_every_point": True,
            "graded_pieces": pieces,
            "socle_by_degree": socles,
            "point_type_definition": {
                "reduction_degree_d_dimension": pieces[str(d)]["reduction_dimension"],
                "socle_degree_d_minus_1_dimension": socles[str(d - 1)]["socle_dimension_in_reduction"],
                "computed_point_type": point_type,
                "historical_formula_value": expected_type,
                "matches": point_type == expected_type,
            },
        }
        assert point_type == expected_type

    result = {
        "label": label,
        "field": str(field),
        "n": n,
        "s": s,
        "d": d,
        "degree_bound_inclusive": degree_bound,
        "points": [[encode_element(x) for x in point] for point in points],
        "least_cutoff": {
            "previous_binomial": comb(d + n - 1, n) if d > 0 else 0,
            "s": s,
            "current_binomial": comb(d + n, n),
            "verified": (d == 0 or comb(d + n - 1, n) < s) and s <= comb(d + n, n),
            "threshold_equality": threshold,
        },
        "degrees": degree_records,
        "generic_position": {
            "lower_degrees_through_d_match": lower_degrees_match,
            "degree_d_evaluation_surjective": onto_at_d,
            "all_degree_stabilization_argument": (
                "For each point P_j and each degree-d interpolation form f_j, choose "
                "a coordinate X_i with X_i(P_j) nonzero.  A scalar multiple of "
                "X_i*f_j is again the j-th evaluation basis vector.  Thus surjectivity "
                "at d propagates inductively, while degrees 0..d were explicitly checked."
            ),
            "verified_all_degrees_for_this_configuration": generic_all_degrees,
        },
        "shadows": shadows,
        "minimal_generator_quotient_dimensions_by_degree": generator_quotients,
        "generator_count_at_d": {
            "I_d_dimension": int(raw[d]["I"].ncols()),
            "new_generators_in_d_plus_1": generator_quotients[str(d + 1)],
            "computed": generator_count,
            "historical_formula_value": historical_nu,
            "matches": generator_count == historical_nu,
        },
        "reduction_and_socle": reduction,
        "all_internal_assertions_passed": True,
        "elapsed_seconds": time.perf_counter() - started,
    }
    assert generic_all_degrees
    assert generator_count == historical_nu
    return result


def projective_points_prime_field(q, n):
    """Canonical representatives: first nonzero coordinate is 1."""
    field = GF(q)
    points = []
    for values in product(range(q), repeat=n + 1):
        if all(value == 0 for value in values):
            continue
        first = next(i for i, value in enumerate(values) if value != 0)
        if values[first] != 1:
            continue
        points.append(tuple(field(value) for value in values))
    assert len(points) == (q ** (n + 1) - 1) // (q - 1)
    return field, points


def linear_form_coverage(field, points):
    q = int(field.cardinality())
    records = []
    for coefficients_int in product(range(q), repeat=len(points[0])):
        if all(c == 0 for c in coefficients_int):
            continue
        coefficients = tuple(field(c) for c in coefficients_int)
        values = [sum((coefficients[i] * point[i] for i in range(len(point))), field.zero())
                  for point in points]
        zero_indices = [i for i, value in enumerate(values) if value == 0]
        records.append({
            "coefficients": list(coefficients_int),
            "values": [encode_element(value) for value in values],
            "zero_point_indices": zero_indices,
            "nonzero_on_all_points": not zero_indices,
        })
    return {
        "nonzero_linear_forms_checked": len(records),
        "forms": records,
        "exists_form_nonzero_on_all_points": any(r["nonzero_on_all_points"] for r in records),
    }


def generic_normalization(base_field, points, n):
    """Use L=v0+z*v1 (+z^2*v2) and return chart points over F_q(z)."""
    polynomial_ring = PolynomialRing(base_field, "z")
    z = polynomial_ring.gen()
    field = FractionField(polynomial_ring)
    coefficients = [field.one()] + [field(z ** i) for i in range(1, n + 1)]
    normalized = []
    L_values = []
    for point in points:
        lifted = [field(x) for x in point]
        L = sum((coefficients[i] * lifted[i] for i in range(n + 1)), field.zero())
        assert L != 0
        transformed = [L] + lifted[1:]
        normalized.append(tuple(value / L for value in transformed))
        L_values.append(L)
    assert all(point[0] == 1 for point in normalized)
    return field, coefficients, L_values, normalized


def compare_normalization(original, normalized, coefficients, L_values):
    degrees = list(range(min(original["degree_bound_inclusive"],
                             normalized["degree_bound_inclusive"]) + 1))
    rank_pairs = []
    for degree in degrees:
        left = original["degrees"][str(degree)]["hilbert_function"]
        right = normalized["degrees"][str(degree)]["hilbert_function"]
        rank_pairs.append({"degree": degree, "homogeneous_rank": left,
                           "normalized_rank": right, "equal": left == right})
    comparison = {
        "linear_form_coefficients": [encode_element(x) for x in coefficients],
        "linear_form_values": [encode_element(x) for x in L_values],
        "all_values_nonzero": all(x != 0 for x in L_values),
        "normalized_affine_coordinates": [point[1:] for point in normalized["points"]],
        "normalized_points_distinct": len({tuple(point) for point in normalized["points"]}) == normalized["s"],
        "evaluation_rank_comparison": rank_pairs,
        "all_tested_hilbert_ranks_equal": all(pair["equal"] for pair in rank_pairs),
        "generator_count_homogeneous": original["generator_count_at_d"]["computed"],
        "generator_count_normalized": normalized["generator_count_at_d"]["computed"],
        "generator_counts_equal": (original["generator_count_at_d"]["computed"] ==
                                   normalized["generator_count_at_d"]["computed"]),
        "reason_for_invariance": (
            "The coordinate change (v0,...,vn)->(L,v1,...,vn) is triangular "
            "with determinant 1.  Dividing each transformed point by its nonzero "
            "L-value only scales the degree-e evaluation row by L(P)^(-e)."
        ),
    }
    assert comparison["all_values_nonzero"]
    assert comparison["normalized_points_distinct"]
    assert comparison["all_tested_hilbert_ranks_equal"]
    assert comparison["generator_counts_equal"]
    return comparison


def main():
    total_started = time.perf_counter()
    diagnostics = []

    # Required obstruction: all three rational points of P^1(F_2).
    F2, p1f2_points = projective_points_prime_field(2, 1)
    assert [[int(x) for x in point] for point in p1f2_points] == [[0, 1], [1, 0], [1, 1]]
    # Reorder to the requested presentation.
    p1f2_points = [(F2(1), F2(0)), (F2(0), F2(1)), (F2(1), F2(1))]
    p1f2_coverage = linear_form_coverage(F2, p1f2_points)
    assert not p1f2_coverage["exists_form_nonzero_on_all_points"]
    p1f2_original = analyze_homogeneous("P1(F2)-homogeneous", F2, p1f2_points, 1)

    F2z, coefficients, L_values, p1f2_normalized_points = generic_normalization(F2, p1f2_points, 1)
    p1f2_normalized = analyze_homogeneous(
        "P1(F2)-normalized-over-F2(z)", F2z, p1f2_normalized_points, 1,
        reduction_variable=0)
    p1f2_comparison = compare_normalization(
        p1f2_original, p1f2_normalized, coefficients, L_values)

    # Direct cubic certificate in the recorded monomial order:
    # X0*X1*(X0+X1) = X0*X1^2 + X0^2*X1 over F2.
    cubic_basis = monomials(2, 3)
    cubic_vector = matrix(F2, [[0], [1], [1], [0]])
    _, cubic_evaluation = evaluation_matrix(F2, p1f2_points, 2, 3)
    cubic_vanishes = all_zero(cubic_evaluation * cubic_vector)
    cubic_spans_I3 = independently_contains(
        cubic_vector, matrix(F2, p1f2_original["degrees"]["3"]["kernel_basis"]["entries"]))
    # The reverse containment plus equal rank makes equality explicit.
    I3_entries = p1f2_original["degrees"]["3"]["kernel_basis"]["entries"]
    I3_matrix = matrix(F2, [[F2(int(x)) for x in row] for row in I3_entries])
    cubic_ideal_equality = cubic_spans_I3 and independently_contains(I3_matrix, cubic_vector)
    assert cubic_vanishes and cubic_ideal_equality

    p1f2 = {
        "homogeneous_points": p1f2_original,
        "linear_form_obstruction_over_F2": p1f2_coverage,
        "normalization": {
            "formula": "L=v0+z*v1; transformed point=(L,v1); affine a=v1/L",
            "normalized_analysis": p1f2_normalized,
            "comparison": p1f2_comparison,
        },
        "principal_ideal_certificate": {
            "polynomial": "X0*X1*(X0+X1)",
            "degree": 3,
            "degree_3_monomial_basis": [list(e) for e in cubic_basis],
            "coefficient_column": encode_matrix(cubic_vector),
            "evaluates_to_zero_at_all_three_points": cubic_vanishes,
            "column_space_equals_computed_I3": cubic_ideal_equality,
            "generator_number_not_3_but_1": True,
            "threshold_formula": "choose(d+n,n-1)=choose(3,0)=1",
            "computed_nu": p1f2_original["generator_count_at_d"]["computed"],
            "computed_normalized_type": p1f2_normalized["reduction_and_socle"]["point_type_definition"]["computed_point_type"],
            "threshold_type_formula": "choose(d+n-1,n-1)=choose(2,0)=1",
        },
    }
    diagnostics.append("P1(F2): obstruction, normalization, cubic generator, shadows, reduction and socles passed")

    # All seven P^2(F_2) points and every six-point subset.
    F2b, p2f2_points = projective_points_prime_field(2, 2)
    assert F2b is F2 and len(p2f2_points) == 7
    p2f2_full_coverage = linear_form_coverage(F2, p2f2_points)
    assert not p2f2_full_coverage["exists_form_nonzero_on_all_points"]
    p2f2_full_original = analyze_homogeneous("P2(F2)-all-7-homogeneous", F2, p2f2_points, 2)
    F2z_2, coeff2, Lvals2, p2f2_full_normalized_points = generic_normalization(F2, p2f2_points, 2)
    p2f2_full_normalized = analyze_homogeneous(
        "P2(F2)-all-7-normalized-over-F2(z)", F2z_2,
        p2f2_full_normalized_points, 2, reduction_variable=0)
    p2f2_full_comparison = compare_normalization(
        p2f2_full_original, p2f2_full_normalized, coeff2, Lvals2)

    subset_screen = []
    generic_subsets = []
    for omitted in range(7):
        subset = [point for i, point in enumerate(p2f2_points) if i != omitted]
        _, E2 = evaluation_matrix(F2, subset, 3, 2)
        rank_sage = int(E2.rank())
        rank_check = independent_rank(rows_of(E2))
        assert rank_sage == rank_check
        generic = rank_sage == 6
        subset_screen.append({
            "omitted_index": omitted,
            "omitted_point": [encode_element(x) for x in p2f2_points[omitted]],
            "degree_2_evaluation": matrix_record(E2, entries=True),
            "generic_position_threshold_test": generic,
        })
        if generic:
            generic_subsets.append((omitted, subset))

    selected_subsets = []
    if generic_subsets:
        omitted, selected = generic_subsets[0]
        selected_original = analyze_homogeneous(
            f"P2(F2)-6-points-omit-{omitted}-homogeneous", F2, selected, 2)
        F2z_s, coeffs, Lvalss, selected_normalized_points = generic_normalization(F2, selected, 2)
        selected_normalized = analyze_homogeneous(
            f"P2(F2)-6-points-omit-{omitted}-normalized", F2z_s,
            selected_normalized_points, 2, reduction_variable=0)
        selected_subsets.append({
            "selection_rule": "first generic subset in omitted-index order",
            "omitted_index": omitted,
            "homogeneous_analysis": selected_original,
            "normalized_analysis": selected_normalized,
            "comparison": compare_normalization(
                selected_original, selected_normalized, coeffs, Lvalss),
        })
        diagnostics.append(f"P2(F2): {len(generic_subsets)}/7 six-point subsets generic; subset omit-{omitted} fully analyzed")
    else:
        diagnostics.append("P2(F2): no generic six-point subset (reported as bounded negative result, not program failure)")

    p2f2 = {
        "canonical_points": [[encode_element(x) for x in point] for point in p2f2_points],
        "all_seven_points": {
            "linear_form_coverage": p2f2_full_coverage,
            "homogeneous_analysis": p2f2_full_original,
            "normalized_analysis": p2f2_full_normalized,
            "comparison": p2f2_full_comparison,
        },
        "six_point_threshold_search": {
            "subsets_checked": 7,
            "target": "n=2,s=6,d=2 and rank(E_2)=6",
            "screen": subset_screen,
            "generic_subset_count": len(generic_subsets),
            "none_is_a_reportable_bounded_outcome_not_a_failure": len(generic_subsets) == 0,
            "selected_full_analyses": selected_subsets,
        },
    }

    # Cheap additional boundary example: every rational point of P^1(F_3).
    F3, p1f3_points = projective_points_prime_field(3, 1)
    p1f3_coverage = linear_form_coverage(F3, p1f3_points)
    assert len(p1f3_points) == 4 and not p1f3_coverage["exists_form_nonzero_on_all_points"]
    p1f3_original = analyze_homogeneous("P1(F3)-all-4-homogeneous", F3, p1f3_points, 1)
    F3z, coeff3, Lvals3, p1f3_normalized_points = generic_normalization(F3, p1f3_points, 1)
    p1f3_normalized = analyze_homogeneous(
        "P1(F3)-all-4-normalized-over-F3(z)", F3z,
        p1f3_normalized_points, 1, reduction_variable=0)
    p1f3 = {
        "linear_form_coverage": p1f3_coverage,
        "homogeneous_analysis": p1f3_original,
        "normalized_analysis": p1f3_normalized,
        "comparison": compare_normalization(
            p1f3_original, p1f3_normalized, coeff3, Lvals3),
    }
    diagnostics.append("P1(F3): all four points and generic rational-function normalization passed")

    # Explicit d=1 threshold boundary witnesses.  These test the degree-zero
    # socle edge case, where the simultaneous product map starts at constants.
    p2f2_coordinate_points = [
        (F2(1), F2(0), F2(0)),
        (F2(0), F2(1), F2(0)),
        (F2(0), F2(0), F2(1)),
    ]
    p2s3_coverage = linear_form_coverage(F2, p2f2_coordinate_points)
    p2s3_original = analyze_homogeneous(
        "P2(F2)-3-coordinate-points-homogeneous", F2, p2f2_coordinate_points, 2)
    F2z_b, coeff_b, Lvals_b, p2s3_normalized_points = generic_normalization(
        F2, p2f2_coordinate_points, 2)
    p2s3_normalized = analyze_homogeneous(
        "P2(F2)-3-coordinate-points-normalized", F2z_b,
        p2s3_normalized_points, 2, reduction_variable=0)
    p2s3_comparison = compare_normalization(
        p2s3_original, p2s3_normalized, coeff_b, Lvals_b)
    p2s3_type = p2s3_normalized["reduction_and_socle"]["point_type_definition"]
    p2s3_socle0 = p2s3_normalized["reduction_and_socle"]["socle_by_degree"]["0"]
    assert p2s3_original["d"] == 1
    assert p2s3_original["generator_count_at_d"]["computed"] == 3
    assert p2s3_type["computed_point_type"] == 2
    assert p2s3_socle0["socle_dimension_in_reduction"] == 0
    assert p2s3_socle0["kernel_equation_zero"]
    assert p2s3_socle0["every_variable_product_in_next_relations_independent"]

    p1f2_coordinate_points = [(F2(1), F2(0)), (F2(0), F2(1))]
    p1s2_coverage = linear_form_coverage(F2, p1f2_coordinate_points)
    p1s2_original = analyze_homogeneous(
        "P1(F2)-2-coordinate-points-homogeneous", F2, p1f2_coordinate_points, 1)
    F2z_c, coeff_c, Lvals_c, p1s2_normalized_points = generic_normalization(
        F2, p1f2_coordinate_points, 1)
    p1s2_normalized = analyze_homogeneous(
        "P1(F2)-2-coordinate-points-normalized", F2z_c,
        p1s2_normalized_points, 1, reduction_variable=0)
    p1s2_comparison = compare_normalization(
        p1s2_original, p1s2_normalized, coeff_c, Lvals_c)
    p1s2_type = p1s2_normalized["reduction_and_socle"]["point_type_definition"]
    p1s2_socle0 = p1s2_normalized["reduction_and_socle"]["socle_by_degree"]["0"]
    assert p1s2_original["d"] == 1
    assert p1s2_original["generator_count_at_d"]["computed"] == 1
    assert p1s2_type["computed_point_type"] == 1
    assert p1s2_socle0["socle_dimension_in_reduction"] == 0

    threshold_d1_cases = {
        "P2_F2_three_coordinate_points": {
            "purpose": "required n=2,s=3,d=1 threshold and degree-zero socle boundary",
            "linear_form_coverage_over_F2": p2s3_coverage,
            "homogeneous_analysis": p2s3_original,
            "normalized_analysis": p2s3_normalized,
            "comparison": p2s3_comparison,
            "explicit_boundary_assertions": {
                "d_equals_1": True,
                "generator_count_equals_3": True,
                "point_type_equals_2": True,
                "degree_zero_socle_vanishes": True,
                "all_constant_products_tested": True,
            },
        },
        "P1_F2_two_coordinate_points": {
            "purpose": "optional n=1,s=2,d=1 threshold boundary",
            "linear_form_coverage_over_F2": p1s2_coverage,
            "homogeneous_analysis": p1s2_original,
            "normalized_analysis": p1s2_normalized,
            "comparison": p1s2_comparison,
            "explicit_boundary_assertions": {
                "d_equals_1": True,
                "generator_count_equals_1": True,
                "point_type_equals_1": True,
                "degree_zero_socle_vanishes": True,
            },
        },
    }
    diagnostics.append(
        "d=1 thresholds: P2(F2) three coordinate points have nu=3, type=2, "
        "socle_0=0; P1(F2) two coordinate points have nu=1, type=1, socle_0=0")

    result = {
        "title": "Exact finite-projective obstruction and normalization experiments",
        "source_scope": (
            "GGR 1984 point-ideal generator and type formulas as represented in "
            "GGR1984.lean; finite projective configurations expose the fixed-chart limitation."
        ),
        "status": (
            "Exact bounded evidence for the explicit configurations only.  It is not a "
            "proof of a universal source statement, generic openness, or a full projective/" 
            "chart equivalence.  Rational-function normalization is computed pointwise and "
            "its ranks/invariants are checked for the listed degree bound."
        ),
        "software": {
            "interpreter": sys.executable,
            "python": sys.version,
            "sage": sage_version,
            "platform": platform.platform(),
            "exact_fields": ["GF(2)", "GF(3)", "GF(2)(z)", "GF(3)(z)"],
            "independent_rank_checker": (
                "local exact Gauss-Jordan implementation, separate from matrix.rank; "
                "uses exact elements of each stated Sage field"
            ),
        },
        "commands": {
            "documentation": (
                "SAGEDOC_PYTHON=/opt/sage-10.9/bin/python sagedoc <GF|PolynomialRing|FractionField|matrix>; "
                "inspect the documentation for the exact-field matrix operations"
            ),
            "experiment": (
                "/opt/sage-10.9/bin/python "
                "Programs/AlgebraicGeometry/GGR1984ProjectiveExperiments.py > "
                "/tmp/ggr1984-projective-experiment.log 2>&1"
            ),
        },
        "bounds": {
            "evaluation_degrees": [0, DEGREE_BOUND],
            "shadow_source_degrees": [0, DEGREE_BOUND - 1],
            "reduction_degrees": [0, DEGREE_BOUND],
            "socle_degrees": [0, DEGREE_BOUND - 1],
            "finite_projects": [
                "all P1(F2)", "all P2(F2)", "all P1(F3)",
                "three coordinate points in P2(F2)",
                "two coordinate points in P1(F2)"
            ],
            "P2_F2_six_point_subsets": "all 7 subsets",
            "randomness": "none",
        },
        "orientation": (
            "Monomials are recursive exponent tuples in increasing first coordinate. "
            "Evaluation: points x monomials. Kernels: coefficient columns. "
            "Multiplication: target monomials x source monomials."
        ),
        "P1_F2_required_case": p1f2,
        "P2_F2_cases": p2f2,
        "additional_P1_F3_case": p1f3,
        "threshold_d1_boundary_cases": threshold_d1_cases,
        "diagnostics": diagnostics,
        "all_assertions_passed": True,
        "elapsed_seconds": time.perf_counter() - total_started,
    }
    OUTPUT.write_text(json.dumps(result, indent=2) + "\n")
    summary = {
        "software": result["software"],
        "bounds": result["bounds"],
        "P1_F2": {
            "no_F2_regular_linear_form": not p1f2_coverage["exists_form_nonzero_on_all_points"],
            "normalized_points": p1f2_comparison["normalized_affine_coordinates"],
            "ranks_0_through_5_equal": p1f2_comparison["all_tested_hilbert_ranks_equal"],
            "nu_homogeneous": p1f2_original["generator_count_at_d"]["computed"],
            "nu_normalized": p1f2_normalized["generator_count_at_d"]["computed"],
            "type_normalized": p1f2_normalized["reduction_and_socle"]["point_type_definition"]["computed_point_type"],
        },
        "P2_F2": {
            "all_7_generic_all_degrees": p2f2_full_original["generic_position"]["verified_all_degrees_for_this_configuration"],
            "generic_six_point_subsets": len(generic_subsets),
            "selected_omitted_indices": [item["omitted_index"] for item in selected_subsets],
        },
        "P1_F3": {
            "point_count": len(p1f3_points),
            "nu": p1f3_original["generator_count_at_d"]["computed"],
            "type": p1f3_normalized["reduction_and_socle"]["point_type_definition"]["computed_point_type"],
        },
        "threshold_d1": {
            "P2_F2_three_coordinate_points": {
                "nu": p2s3_original["generator_count_at_d"]["computed"],
                "type": p2s3_type["computed_point_type"],
                "socle_degree_zero": p2s3_socle0["socle_dimension_in_reduction"],
            },
            "P1_F2_two_coordinate_points": {
                "nu": p1s2_original["generator_count_at_d"]["computed"],
                "type": p1s2_type["computed_point_type"],
                "socle_degree_zero": p1s2_socle0["socle_dimension_in_reduction"],
            },
        },
        "diagnostics": diagnostics,
        "all_assertions_passed": True,
        "elapsed_seconds": result["elapsed_seconds"],
        "result_file": str(OUTPUT),
    }
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
