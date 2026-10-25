#!/usr/bin/env python3
"""Exact bounded experiments for arXiv:2010.11112.

Run with Sage Python:

    SAGEDOC_PYTHON=/opt/sage-10.9/bin/python \
      /opt/sage-10.9/bin/python Programs/Combinatorics/MonomialGraphExperiments.py

All mathematical certification below uses elementary integer/bit-mask code.  Sage
is imported only to record the environment, construct duplicate graphs, and probe
the documented Graph methods; Sage's optimizers do not supply any reported count.
"""

from __future__ import annotations

from functools import lru_cache
from itertools import combinations
from math import comb
import inspect
import json
import os
from pathlib import Path
from tempfile import gettempdir
import platform
import subprocess
import time
from typing import Iterable

HERE = Path(__file__).resolve().parent
OUTPUT = Path(gettempdir()) / "monomial-graph-experiment-results.json"


def compositions(d: int, n: int) -> list[tuple[int, ...]]:
    """All labeled weak n-compositions of d, in lexicographic prefix order."""
    if n == 1:
        return [(d,)]
    return [(x,) + tail for x in range(d + 1) for tail in compositions(d - x, n - 1)]


def make_graph(n: int, d: int) -> dict:
    vertices = compositions(d, n)
    index = {v: i for i, v in enumerate(vertices)}
    neighbors = [0] * len(vertices)
    edges: list[tuple[int, int]] = []
    l1_equivalence = True
    for i, u in enumerate(vertices):
        for j in range(i + 1, len(vertices)):
            v = vertices[j]
            by_l1 = sum(abs(a - b) for a, b in zip(u, v)) == 2
            by_lcm = sum(max(a, b) for a, b in zip(u, v)) == d + 1
            l1_equivalence &= by_l1 == by_lcm
            if by_l1:
                neighbors[i] |= 1 << j
                neighbors[j] |= 1 << i
                edges.append((i, j))
    return {
        "n": n,
        "d": d,
        "vertices": vertices,
        "index": index,
        "neighbors": neighbors,
        "edges": edges,
        "l1_lcm_equivalent_all_pairs": l1_equivalence,
    }


def bits(mask: int) -> Iterable[int]:
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def mask_vertices(mask: int, vertices: list[tuple[int, ...]]) -> list[list[int]]:
    return [list(vertices[i]) for i in bits(mask)]


def maximum_independent_sets(neighbors: list[int]) -> tuple[int, int, int, dict]:
    """Return (alpha, number of maximum sets, one witness mask, diagnostics).

    The complete recurrence partitions independent sets into the disjoint cases
    that omit v and contain v.  Containing v removes its closed neighborhood.
    Isolated vertices and connected components are exact factorizations.  Thus
    both the optimum and its *labeled* multiplicity are certified, with no
    quotient by coordinate permutations or other automorphisms.
    """
    calls = 0

    def component(start: int, state: int) -> int:
        reached = start
        frontier = start
        while frontier:
            expanded = 0
            for v in bits(frontier):
                expanded |= neighbors[v] & state
            expanded &= ~reached
            reached |= expanded
            frontier = expanded
        return reached

    @lru_cache(maxsize=None)
    def solve(state: int) -> tuple[int, int, int]:
        nonlocal calls
        calls += 1
        if not state:
            return (0, 1, 0)

        isolated = 0
        for v in bits(state):
            if not (neighbors[v] & state):
                isolated |= 1 << v
        if isolated:
            a, count, witness = solve(state & ~isolated)
            return (a + isolated.bit_count(), count, witness | isolated)

        first = state & -state
        comp = component(first, state)
        if comp != state:
            a1, c1, w1 = solve(comp)
            a2, c2, w2 = solve(state & ~comp)
            return (a1 + a2, c1 * c2, w1 | w2)

        # Maximum current degree is a standard exact branching heuristic.
        v = max(bits(state), key=lambda x: (neighbors[x] & state).bit_count())
        vbit = 1 << v
        a0, c0, w0 = solve(state & ~vbit)
        a1, c1, w1 = solve(state & ~vbit & ~neighbors[v])
        a1 += 1
        w1 |= vbit
        if a1 > a0:
            return (a1, c1, w1)
        if a0 > a1:
            return (a0, c0, w0)
        return (a0, c0 + c1, w0)

    answer = solve((1 << len(neighbors)) - 1)
    info = solve.cache_info()
    return (*answer, {"states_evaluated": calls, "cache_hits": info.hits, "cache_size": info.currsize})


def all_subsets_independence(neighbors: list[int]) -> tuple[int, int, int]:
    """Independent elementary checker, intentionally enumerating every subset."""
    size = len(neighbors)
    if size > 15:
        raise ValueError("all-subsets cross-check is deliberately capped at 15 vertices")
    best = -1
    count = 0
    witness = 0
    for state in range(1 << size):
        independent = True
        for v in bits(state):
            if neighbors[v] & state:
                independent = False
                break
        if independent:
            k = state.bit_count()
            if k > best:
                best, count, witness = k, 1, state
            elif k == best:
                count += 1
    return best, count, witness


def minimum_dominating_sets(neighbors: list[int], independent: bool) -> tuple[int, int, list[int], list[int]]:
    """Enumerate combinations by increasing cardinality; return all first optima.

    Coverage is closed-neighborhood coverage, so this is ordinary domination,
    not total domination.  If ``independent`` is true, candidates containing an
    edge are rejected.  Exhausting every smaller cardinality certifies minimum.
    """
    nverts = len(neighbors)
    full = (1 << nverts) - 1
    closed = [(1 << v) | neighbors[v] for v in range(nverts)]
    for k in range(nverts + 1):
        count = 0
        witness = 0
        all_optima: list[int] = []
        for choice in combinations(range(nverts), k):
            state = sum(1 << v for v in choice)
            if independent and any(neighbors[v] & state for v in choice):
                continue
            covered = 0
            for v in choice:
                covered |= closed[v]
            if covered == full:
                count += 1
                witness = witness or state
                all_optima.append(state)
        if count:
            return k, count, [witness], all_optima
    raise AssertionError("the full vertex set must dominate")


def validate_graph(g: dict) -> dict:
    n, d = g["n"], g["d"]
    vertices, edges, neighbors = g["vertices"], g["edges"], g["neighbors"]
    symmetric = all(bool(neighbors[i] & (1 << j)) == bool(neighbors[j] & (1 << i))
                    for i in range(len(vertices)) for j in range(len(vertices)))
    return {
        "vertex_count": len(vertices),
        "expected_vertex_count": comb(d + n - 1, n - 1),
        "vertex_count_matches_weak_compositions": len(vertices) == comb(d + n - 1, n - 1),
        "edge_count": len(edges),
        "loopless": all(not (neighbors[i] & (1 << i)) for i in range(len(vertices))),
        "undirected_symmetric": symmetric,
        "l1_distance_2_equivalent_to_sum_coordinatewise_max_d_plus_1": g["l1_lcm_equivalent_all_pairs"],
    }


def sage_probe() -> dict:
    from sage.all import Graph
    from sage.version import version as sage_version

    test = make_graph(3, 3)
    sage_graph = Graph([list(range(len(test["vertices"]))), test["edges"]], format="vertices_and_edges")
    method_data = {}
    for name in ("independent_set", "dominating_set"):
        method = getattr(Graph, name)
        method_data[name] = {
            "signature": str(inspect.signature(method)),
            "doc_first_nonempty_line": next(line.strip() for line in (method.__doc__ or "").splitlines() if line.strip()),
        }
    # Probe calls only.  These results are cross-checks, never the enumerator.
    sage_mis = sage_graph.independent_set(algorithm="Cliquer")
    sage_dom = sage_graph.dominating_set()

    env = os.environ.copy()
    env["SAGEDOC_PYTHON"] = "/opt/sage-10.9/bin/python"
    proc = subprocess.run(["sagedoc", "Graph"], env=env, text=True, capture_output=True, check=True)
    envelope = json.loads(proc.stdout)
    exact = envelope.get("matches", [])
    return {
        "python_executable": os.path.realpath(os.sys.executable),
        "python_version": platform.python_version(),
        "sage_version": sage_version,
        "sage_Graph_class": f"{Graph.__module__}.{Graph.__qualname__}",
        "sagedoc": {
            "command": "SAGEDOC_PYTHON=/opt/sage-10.9/bin/python sagedoc Graph",
            "mode": envelope.get("mode"),
            "exact_match_count": len(exact),
            "first_match": {k: exact[0].get(k) for k in ("name", "qualname", "kind", "signature")} if exact else None,
        },
        "method_probes": method_data,
        "duplicate_G_3_3": {
            "order": sage_graph.order(),
            "size": sage_graph.size(),
            "allows_loops": sage_graph.allows_loops(),
            "directed": sage_graph.is_directed(),
            "cliquer_independent_set_size": len(sage_mis),
            "default_dominating_set_size": len(sage_dom),
        },
    }


def main() -> None:
    started = time.perf_counter()
    results: dict = {
        "schema_version": 1,
        "source": {
            "paper": "arXiv:2010.11112v2 (main.tex; version dated 2021-03-14)",
            "definition": "Vertices are labeled weak n-compositions of d; distinct vertices adjacent iff L1 distance is 2 (equivalently degree of monomial lcm is d+1).",
            "count_semantics": "a_n(d) counts all labeled maximum independent vertex subsets; no symmetry quotient.",
        },
        "environment": sage_probe(),
        "maximum_independent_sets": [],
        "all_subsets_cross_checks": [],
        "domination": [],
        "source_counterexample": {},
        "diagnostics": [],
    }

    # Required core ranges plus d=9..11 for n=3: a preliminary exact run
    # completed all three in under four seconds on the recorded environment.
    ranges = {3: range(0, 12), 4: range(0, 6), 5: range(0, 4)}
    graphs: dict[tuple[int, int], dict] = {}
    for n, ds in ranges.items():
        for d in ds:
            case_start = time.perf_counter()
            g = graphs.setdefault((n, d), make_graph(n, d))
            alpha, count, witness, diag = maximum_independent_sets(g["neighbors"])
            row = {
                "n": n,
                "d": d,
                **validate_graph(g),
                "alpha": alpha,
                "maximum_independent_set_count_a_n_d": count,
                "representative_maximum_independent_set": mask_vertices(witness, g["vertices"]),
                "algorithm": "exact include/exclude recurrence with disjoint cases, component factorization, isolated-vertex reduction, and memoization",
                "algorithm_diagnostics": diag,
                "elapsed_seconds": round(time.perf_counter() - case_start, 6),
            }
            results["maximum_independent_sets"].append(row)

            if len(g["vertices"]) <= 15:
                check_start = time.perf_counter()
                a2, c2, w2 = all_subsets_independence(g["neighbors"])
                results["all_subsets_cross_checks"].append({
                    "n": n,
                    "d": d,
                    "vertex_count": len(g["vertices"]),
                    "subsets_examined": 1 << len(g["vertices"]),
                    "alpha": a2,
                    "maximum_count": c2,
                    "agrees_with_recursive_result": (a2, c2) == (alpha, count),
                    "representative": mask_vertices(w2, g["vertices"]),
                    "elapsed_seconds": round(time.perf_counter() - check_start, 6),
                })

    # Exhaustive ordinary and independent domination over this complete rectangle.
    for n in range(1, 5):
        for d in range(0, 5):
            case_start = time.perf_counter()
            g = graphs.setdefault((n, d), make_graph(n, d))
            gamma, gamma_count, gamma_w, _ = minimum_dominating_sets(g["neighbors"], independent=False)
            indom, indom_count, indom_w, _ = minimum_dominating_sets(g["neighbors"], independent=True)
            results["domination"].append({
                "n": n,
                "d": d,
                **validate_graph(g),
                "gamma": gamma,
                "minimum_dominating_set_count": gamma_count,
                "gamma_witness": mask_vertices(gamma_w[0], g["vertices"]),
                "independent_domination_i": indom,
                "minimum_independent_dominating_set_count": indom_count,
                "independent_domination_witness": mask_vertices(indom_w[0], g["vertices"]),
                "equal": gamma == indom,
                "algorithm": "all vertex combinations in increasing cardinality; complete exhaustion of smaller sizes",
                "elapsed_seconds": round(time.perf_counter() - case_start, 6),
            })

    # The paper's six vertices at main.tex:759 (ignoring the doubled comma typo).
    X = [(3, 0, 1), (2, 2, 0), (2, 1, 1), (1, 1, 2), (1, 0, 3), (0, 2, 2)]
    base = make_graph(3, 4)
    xi = [base["index"][x] for x in X]
    xneighbors = [0] * len(X)
    xedges: list[tuple[int, int]] = []
    for a, b in combinations(range(len(X)), 2):
        if base["neighbors"][xi[a]] & (1 << xi[b]):
            xneighbors[a] |= 1 << b
            xneighbors[b] |= 1 << a
            xedges.append((a, b))
    gamma, gc, _, gamma_all = minimum_dominating_sets(xneighbors, independent=False)
    indom, ic, _, indom_all = minimum_dominating_sets(xneighbors, independent=True)
    results["source_counterexample"] = {
        "paper_vertices_in_source_order": [list(x) for x in X],
        "edge_index_pairs": [list(e) for e in xedges],
        "edges_as_exponent_tuples": [[list(X[a]), list(X[b])] for a, b in xedges],
        "gamma": gamma,
        "all_minimum_dominating_sets": [mask_vertices(s, X) for s in gamma_all],
        "independent_domination_i": indom,
        "all_minimum_independent_dominating_sets": [mask_vertices(s, X) for s in indom_all],
        "minimum_counts": {"dominating": gc, "independent_dominating": ic},
        "paper_claim_gamma_2_i_3_verified": gamma == 2 and indom == 3,
        "algorithm": "complete all-subsets-by-cardinality enumeration on the six-vertex induced graph",
    }

    # Explicitly encode source discrepancies rather than silently replacing them.
    alpha5 = {r["d"]: r["alpha"] for r in results["maximum_independent_sets"] if r["n"] == 5}
    a3 = {r["d"]: r["maximum_independent_set_count_a_n_d"] for r in results["maximum_independent_sets"] if r["n"] == 3}
    a4 = {r["d"]: r["maximum_independent_set_count_a_n_d"] for r in results["maximum_independent_sets"] if r["n"] == 4}
    a5 = {r["d"]: r["maximum_independent_set_count_a_n_d"] for r in results["maximum_independent_sets"] if r["n"] == 5}
    alpha3_formula_agrees = all(
        r["alpha"] == (((r["d"] + 2) * (r["d"] + 1) + 5) // 6)
        for r in results["maximum_independent_sets"] if r["n"] == 3 and r["d"] not in (2, 4)
    )
    results["diagnostics"].append({
        "kind": "source_agreement",
        "alpha_3_ceiling_formula_agrees_for_d_0_through_11_excluding_source_exceptions_2_4": alpha3_formula_agrees,
        "alpha_3_formula_exceptions": {"2": 3, "4": 6},
        "a_3_d_0_through_11": [a3[d] for d in range(12)],
        "howroyd_base_period_d_9_through_11_expected": [1, 27, 27],
        "howroyd_base_period_agrees": [a3[d] for d in range(9, 12)] == [1, 27, 27],
        "a_4_d_0_through_5": [a4[d] for d in range(6)],
        "paper_a_4_prefix_agrees": [a4[d] for d in range(6)] == [1, 4, 1, 80, 1, 944],
        "a_5_d_0_through_3": [a5[d] for d in range(4)],
        "paper_a_5_prefix_agrees": [a5[d] for d in range(4)] == [1, 5, 1, 705],
    })
    results["diagnostics"].append({
        "kind": "source_discrepancy",
        "source_text": "main.tex says {alpha_5(d)} for d>=0 begins [1,5,7,16,26,...]",
        "computed_exact_prefix_d_0_through_3": [alpha5[d] for d in range(4)],
        "explanation": "At d=1, G_5(1)=K_5, so alpha_5(1)=1, not 5. The displayed source sequence cannot be indexed from d=0 as stated. This experiment does not infer a repaired indexing.",
    })
    results["diagnostics"].append({
        "kind": "bounded_scope",
        "statement": "No finite computation proves the eventual periodicity, eventual uniqueness, universal i=gamma conjecture, or Wagon's d>=14 formula. The automatic certified MIS ranges are n=3,d=0..11; n=4,d=0..5; n=5,d=0..3. Domination is certified only for n=1..4,d=0..4.",
    })
    # Fail loudly on implementation/construction disagreement rather than merely
    # writing false diagnostics beside a successful process exit.
    invariant_keys = ("vertex_count_matches_weak_compositions", "loopless",
                      "undirected_symmetric",
                      "l1_distance_2_equivalent_to_sum_coordinatewise_max_d_plus_1")
    for row in results["maximum_independent_sets"] + results["domination"]:
        assert all(row[key] for key in invariant_keys), row
    assert all(row["agrees_with_recursive_result"] for row in results["all_subsets_cross_checks"])
    # These are expectations from the independently inspected source and tiny
    # induced witness, not additional assumptions in any optimization routine.
    assert results["source_counterexample"]["paper_claim_gamma_2_i_3_verified"]
    assert alpha3_formula_agrees
    results["total_elapsed_seconds"] = round(time.perf_counter() - started, 6)
    OUTPUT.write_text(json.dumps(results, indent=2, sort_keys=False) + "\n", encoding="utf-8")
    print(f"wrote {OUTPUT}")
    print(f"elapsed {results['total_elapsed_seconds']} seconds")


if __name__ == "__main__":
    main()
