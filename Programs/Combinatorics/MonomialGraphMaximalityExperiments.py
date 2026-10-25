#!/usr/bin/env python3
"""Exact monomial-graph maximality diagnostic; Sage is used only for maximal-clique enumeration.

Finite labelled exponent tuples; no graph-isomorphism quotient. Matrices are
quotiented ONLY by independent row/column permutations, not transposition.
The independent elementary all-subsets checker does not use Sage graph code.
"""
from pathlib import Path
from tempfile import gettempdir
from itertools import combinations
import json
import math
import sys
import time
from sage.all import Graph
from sage.version import version


def compositions(n, d):
    if n == 1:
        yield (d,)
    else:
        for a in range(d + 1):
            for rest in compositions(n - 1, d - a):
                yield (a,) + rest


def matrix_orbit(m):
    a, b, c, d = m
    return {(a, b, c, d), (c, d, a, b), (b, a, d, c), (d, c, b, a)}


def elementary_sets(vertices, edges):
    """Every subset is checked, including empty and isolated vertices."""
    size = len(vertices)
    neighbors = [0] * size
    for i, j in edges:
        neighbors[i] |= 1 << j
        neighbors[j] |= 1 << i
    maximal = []
    for mask in range(1 << size):
        if any(mask & (1 << i) and mask & neighbors[i] for i in range(size)):
            continue
        if any(not mask & (1 << i) and not mask & neighbors[i] for i in range(size)):
            continue
        maximal.append(tuple(i for i in range(size) if mask & (1 << i)))
    return set(maximal)


def main():
    start = time.perf_counter()
    cases = []
    for degree in range(4):
        vertices = list(compositions(4, degree))
        assert len(vertices) == math.comb(degree + 3, 3)
        edges = [(i, j) for i, j in combinations(range(len(vertices)), 2)
                 if sum(max(a, b) for a, b in zip(vertices[i], vertices[j])) == degree + 1]
        graph = Graph([list(range(len(vertices))), edges], format='vertices_and_edges',
                      loops=False, multiedges=False)
        maximal = {tuple(sorted(s)) for s in graph.complement().cliques_maximal(algorithm='native')}
        independent = elementary_sets(vertices, edges)
        assert maximal == independent
        alpha = max(map(len, maximal))
        maximum = {s for s in maximal if len(s) == alpha}
        representatives = sorted({min(matrix_orbit(m)) for m in vertices})
        # Independently verify four explicitly generated transforms preserve sum,
        # are closed under both generators, and partition the full matrix set.
        orbits = [matrix_orbit(m) for m in representatives]
        assert set().union(*orbits) == set(vertices)
        assert sum(map(len, orbits)) == len(vertices)
        for orbit in orbits:
            for m in orbit:
                assert matrix_orbit(m) == orbit
        formula = ((degree // 2 + 1) ** 3 + 2 * (degree // 2 + 1)) // 3 if degree % 2 == 0 else ((degree // 2 + 1) * (degree // 2 + 2) * (degree + 2)) // 6
        assert alpha == len(representatives) == formula
        cases.append(dict(degree=degree, vertices=len(vertices), edges=len(edges),
                          alpha=alpha, maximal_set_count=len(maximal),
                          maximum_set_count=len(maximum), matrix_orbit_count=len(orbits),
                          matrix_representatives=representatives,
                          maximal_independent_sets=[[vertices[i] for i in s] for s in sorted(maximal)],
                          all_subsets_checked=1 << len(vertices)))
    one = cases[1]
    assert one['vertices'] == 4 and one['edges'] == 6
    assert one['maximal_set_count'] == one['maximum_set_count'] == 4
    assert one['matrix_orbit_count'] == one['alpha'] == 1
    two = cases[2]
    sole_maximum = [s for s in two['maximal_independent_sets'] if len(s) == two['alpha']]
    pure_powers = {tuple(2 if j == i else 0 for j in range(4)) for i in range(4)}
    assert len(sole_maximum) == 1 and {tuple(v) for v in sole_maximum[0]} == pure_powers
    assert len({min(matrix_orbit(v)) for v in pure_powers}) == 1
    result = dict(interpreter=sys.executable, python=sys.version, sage=version,
                  algorithm='Sage native maximal cliques in complement; independent exhaustive bitmask checker',
                  domain='n=4, d=0..3, labelled loopless undirected graphs; all row/column matrix orbits, no transpose',
                  cases=cases, elapsed_seconds=time.perf_counter() - start,
                  conclusion='Literal families-of-(maximal or maximum)-sets bijection fails at d=1 (4 versus 1); theorem compares alpha=1 with orbit count=1. No general conjecture proved or refuted beyond this literal reading.')
    target = (Path(gettempdir()) / 'monomial-graph-maximality-results.json')
    target.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
