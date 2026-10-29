#!/usr/bin/env python3
"""Independent direct checker for the fixed-horizon ADT2 capacitated Hall artifacts.

This program does not import or invoke the producer.  It reconstructs every
eligibility set from the immutable prefix, checks complete neighborhoods and
integer arithmetic, and checks allocation certificates as allocations rather
than replaying augmenting paths.
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import math
import os
import platform
import sys
import time
from collections import defaultdict
from pathlib import Path

# These are configured only by the guarded CLI, never during import.
INPUT: Path
BASE: Path
ANCHOR8: Path
ANCHOR8_INDEX: Path
SEEDED: Path
SEEDED_INDEX: Path
CUTS: Path
INTERVALS: Path
SUMMARY: Path
REPORT: Path
ENRICHED_CUTS: Path
EXPECTED_INPUT_SHA256 = "2d6b5abe9ac38e5a548b127fe802a74a399a79bf83e3b2daa4786de8df8961e3"
EXPECTED_HORIZON = 61898
EXPECTED_INTERVAL_THRESHOLDS = (1, 2, 3, 4, 8, 16, 32, 64, 128, 256, 512, 1024)
EXPECTED_CUT_KEYS = {
    "id", "kind", "claim", "anchor", "categories", "demand", "capacity", "slack",
    "spike_count", "resource_count", "spikes", "complete_resources",
}
EXPECTED_CUT_KINDS = {
    "global_exact_witness", "exact_temporal_interval_minimum",
    "fixed_candidate", "exact_anchored_minimum",
}


def require(condition: bool, message: str) -> None:
    if not condition:
        raise AssertionError(message)


def sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def parse_prefix():
    A = [0]
    V = [[]]
    with INPUT.open() as f:
        for expected, line in enumerate(f, 1):
            fields = [int(x) for x in line.split()]
            require(len(fields) >= 2, f"short input row {expected}")
            n, a, *fan = fields
            require(n == expected, f"nonsequential input row {expected}: got {n}")
            require(a == len(fan), f"fan cardinality mismatch at {n}")
            require(len(set(fan)) == len(fan), f"duplicate fan entry at {n}")
            require(all(1 <= j < n for j in fan), f"nonhistorical fan entry at {n}")
            A.append(a)
            V.append(fan)
    require(len(A) - 1 == EXPECTED_HORIZON, "wrong horizon")
    return A, V


def parse_tsv_index(path: Path, expected_header: list[str]):
    result = {}
    order = []
    with path.open(newline="") as f:
        reader = csv.DictReader(f, delimiter="\t")
        require(reader.fieldnames == expected_header, f"wrong header in {path}")
        for row in reader:
            a = int(row[expected_header[0]])
            require(a not in result, f"duplicate index anchor {a} in {path}")
            result[a] = {k: int(v) for k, v in row.items()}
            order.append(a)
    require(order == sorted(order), f"index anchors not increasing in {path}")
    return result


class DSU:
    def __init__(self, n: int):
        self.p = list(range(n))
        self.sz = [1] * n

    def find(self, x: int) -> int:
        p = self.p
        while p[x] != x:
            p[x] = p[p[x]]
            x = p[x]
        return x

    def union(self, a: int, b: int) -> None:
        a, b = self.find(a), self.find(b)
        if a == b:
            return
        if self.sz[a] < self.sz[b]:
            a, b = b, a
        self.p[b] = a
        self.sz[a] += self.sz[b]


class SqrtRangeMin:
    """Independent range-add/range-min structure used only to audit interval optima."""
    def __init__(self, values: list[int], block_size: int = 128):
        self.a = values[:]
        self.n = len(values)
        self.bs = block_size
        self.nb = (self.n + block_size - 1) // block_size
        self.lazy = [0] * self.nb
        self.mn = [0] * self.nb
        self.arg = [0] * self.nb
        for b in range(self.nb):
            self.rebuild(b)

    def rebuild(self, b: int) -> None:
        lo, hi = b * self.bs, min(self.n, (b + 1) * self.bs)
        k = min(range(lo, hi), key=lambda i: (self.a[i], i))
        self.mn[b], self.arg[b] = self.a[k], k

    def add(self, left: int, right: int, amount: int) -> None:
        if left > right:
            return
        bl, br = left // self.bs, right // self.bs
        if bl == br:
            for i in range(left, right + 1):
                self.a[i] += amount
            self.rebuild(bl)
            return
        end_left = (bl + 1) * self.bs
        for i in range(left, end_left):
            self.a[i] += amount
        self.rebuild(bl)
        for b in range(bl + 1, br):
            self.lazy[b] += amount
        for i in range(br * self.bs, right + 1):
            self.a[i] += amount
        self.rebuild(br)

    def query(self, left: int, right: int) -> tuple[int, int]:
        require(left <= right, "empty range-min query")
        bl, br = left // self.bs, right // self.bs
        best = (10**30, 10**30)
        if bl == br:
            z = self.lazy[bl]
            for i in range(left, right + 1):
                best = min(best, (self.a[i] + z, i))
            return best
        z = self.lazy[bl]
        for i in range(left, (bl + 1) * self.bs):
            best = min(best, (self.a[i] + z, i))
        for b in range(bl + 1, br):
            best = min(best, (self.mn[b] + self.lazy[b], self.arg[b]))
        z = self.lazy[br]
        for i in range(br * self.bs, right + 1):
            best = min(best, (self.a[i] + z, i))
        return best


def main() -> None:
    global INPUT, BASE, ANCHOR8, ANCHOR8_INDEX, SEEDED, SEEDED_INDEX
    global CUTS, INTERVALS, SUMMARY, REPORT, ENRICHED_CUTS
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("directory", type=Path, help="existing cut producer output directory")
    args = parser.parse_args()
    INPUT = args.input.resolve(strict=True)
    directory = args.directory.resolve(strict=True)
    BASE, ANCHOR8, ANCHOR8_INDEX = (directory / n for n in ("base.tsv", "anchor8.tsv", "anchor8_index.tsv"))
    SEEDED, SEEDED_INDEX = (directory / n for n in ("seeded.tsv", "seeded_index.tsv"))
    CUTS, INTERVALS, SUMMARY = (directory / n for n in ("cuts.jsonl", "intervals.tsv", "summary.json"))
    REPORT, ENRICHED_CUTS = (directory / n for n in ("check_report.json", "cuts_enriched.jsonl"))
    started = time.monotonic()
    require(sha256(INPUT) == EXPECTED_INPUT_SHA256, "input SHA-256 mismatch")
    A, V = parse_prefix()
    N = len(A) - 1
    spikes = [n for n in range(2, N + 1) if A[n] > 3]
    resources = [j for j in range(2, N + 1) if A[j] < 3]
    spike_set, resource_set = set(spikes), set(resources)
    demand = {n: A[n] - 3 for n in spikes}
    capacity = {j: 3 - A[j] for j in resources}
    total_demand, total_capacity = sum(demand.values()), sum(capacity.values())
    require(1 not in resource_set, "root was admitted as a resource")

    # Reconstruct the literal unrestricted two-step selected-fan union.  Sets
    # deduplicate every physical resource regardless of how many routes reach it.
    eligibility: dict[int, frozenset[int]] = {}
    resource_incidence: dict[int, list[int]] = {r: [] for r in resources}
    edge_count = 0
    for n in spikes:
        e = set()
        for k in V[n]:
            if k in resource_set:
                e.add(k)
            for j in V[k]:
                if j in resource_set:
                    e.add(j)
        eligibility[n] = frozenset(e)
        edge_count += len(e)
        for r in e:
            resource_incidence[r].append(n)
    require((len(spikes), len(resources), edge_count, total_demand, total_capacity) ==
            (12573, 39720, 325686, 54004, 59115), "fixed-model count mismatch")

    # Base allocation: the certificate lists only positive spike-resource flows.
    base_alloc: dict[tuple[int, int], int] = {}
    base_row = defaultdict(int)
    base_col = defaultdict(int)
    with BASE.open(newline="") as f:
        reader = csv.DictReader(f, delimiter="\t")
        require(reader.fieldnames == ["spike", "resource", "amount"], "wrong base-flow header")
        previous = None
        for row in reader:
            s, r, x = int(row["spike"]), int(row["resource"]), int(row["amount"])
            require(x > 0, "base certificate contains nonpositive entry")
            require(s in spike_set and r in eligibility[s], "ineligible base allocation")
            require((s, r) not in base_alloc, "duplicate base allocation edge")
            require(previous is None or previous < (s, r), "base allocation not strictly ordered")
            previous = (s, r)
            base_alloc[s, r] = x
            base_row[s] += x
            base_col[r] += x
    require(all(base_row[s] == demand[s] for s in spikes), "base demand conservation failed")
    require(all(0 <= base_col[r] <= capacity[r] for r in resources), "base physical capacity failed")
    base_row_value = sum(base_row.values())
    base_column_value = sum(base_col.values())
    require(base_row_value == total_demand and base_column_value == total_demand,
            "wrong base allocation value")

    def check_signed_allocations(cert_path: Path, index_path: Path, mode: str,
                                 required_anchors: set[int] | None,
                                 expected_values: dict[int, int] | None):
        index = parse_tsv_index(index_path,
            ["anchor", "extra_demand" if mode == "all_anchor" else "additional_flow",
             "nonzero_adjustments", "l1_adjustment"])
        if required_anchors is not None:
            require(set(index) == required_anchors, f"{mode}: wrong anchor coverage")
        key_value = "extra_demand" if mode == "all_anchor" else "additional_flow"
        seen_anchors = []
        lines_total = 0
        with cert_path.open(newline="") as f:
            reader = csv.DictReader(f, delimiter="\t")
            require(reader.fieldnames == ["anchor", "spike", "resource", "delta"],
                    f"{mode}: wrong adjustment header")
            pending = None
            group_rows = []

            def verify_group(anchor, rows):
                nonlocal lines_total
                require(anchor in index, f"{mode}: certificate anchor missing from index")
                extra = index[anchor][key_value]
                if expected_values is not None:
                    require(extra == expected_values[anchor], f"{mode}: wrong indexed value at {anchor}")
                delta = {}
                row_delta = defaultdict(int)
                col_delta = defaultdict(int)
                l1 = 0
                previous_edge = None
                for s, r, x in rows:
                    require(x != 0, f"{mode}: zero adjustment")
                    require(s in spike_set and r in eligibility[s], f"{mode}: ineligible adjustment")
                    require((s, r) not in delta, f"{mode}: duplicate adjusted edge")
                    require(previous_edge is None or previous_edge < (s, r), f"{mode}: group not edge-ordered")
                    previous_edge = (s, r)
                    delta[s, r] = x
                    row_delta[s] += x
                    col_delta[r] += x
                    l1 += abs(x)
                    require(base_alloc.get((s, r), 0) + x >= 0,
                            f"{mode}: adjustment makes eligibility flow negative")
                require(len(rows) == index[anchor]["nonzero_adjustments"],
                        f"{mode}: adjustment count mismatch")
                require(l1 == index[anchor]["l1_adjustment"], f"{mode}: L1 mismatch")
                require(row_delta[anchor] == extra, f"{mode}: anchor row increment mismatch")
                require(all(s == anchor or x == 0 for s, x in row_delta.items()),
                        f"{mode}: nonanchor row conservation failed")
                for r, dx in col_delta.items():
                    require(0 <= base_col[r] + dx <= capacity[r],
                            f"{mode}: physical capacity failed at anchor {anchor}, resource {r}")
                # Unchanged rows/columns inherit validity from the independently checked base allocation.
                require(base_column_value + sum(col_delta.values()) == total_demand + extra,
                        f"{mode}: augmented sink-column value mismatch")
                require(base_row_value + sum(row_delta.values()) == total_demand + extra,
                        f"{mode}: augmented source-row value mismatch")
                lines_total += len(rows)

            for row in reader:
                a, s, r, x = (int(row[k]) for k in ("anchor", "spike", "resource", "delta"))
                if pending is None:
                    pending = a
                if a != pending:
                    verify_group(pending, group_rows)
                    seen_anchors.append(pending)
                    require(a > pending, f"{mode}: anchor groups not increasing")
                    pending, group_rows = a, []
                group_rows.append((s, r, x))
            if pending is not None:
                verify_group(pending, group_rows)
                seen_anchors.append(pending)
        # An anchor with no adjustment lines would be absent, but every certified value is positive.
        require(set(seen_anchors) == set(index), f"{mode}: index/certificate group mismatch")
        return index, lines_total

    all_values = {s: 8 for s in spikes}
    anchor_index, anchor_lines = check_signed_allocations(
        ANCHOR8, ANCHOR8_INDEX, "all_anchor", set(spikes), all_values)

    # Complete-neighborhood and arithmetic checking of every retained cut.
    cut_records = []
    cut_report_by_id = {}
    enriched_cut_records = []
    enriched_cut_by_id = {}
    temporal_cut_bindings = []
    cut_ids = set()
    anchored_cut_values = {}
    spike_rank = {s: i for i, s in enumerate(spikes)}
    resource_rank = {r: i for i, r in enumerate(resources)}
    with CUTS.open() as f:
        for line_number, line in enumerate(f, 1):
            c = json.loads(line)
            require(set(c) == EXPECTED_CUT_KEYS, f"wrong cut schema at line {line_number}")
            require(c["kind"] in EXPECTED_CUT_KINDS, f"unknown cut kind at line {line_number}")
            require(isinstance(c["claim"], str) and c["claim"], f"missing producer claim at line {line_number}")
            require(isinstance(c["categories"], list) and c["categories"] == sorted(set(c["categories"])),
                    f"invalid cut categories at line {line_number}")
            require(c["id"] not in cut_ids, f"duplicate cut id at line {line_number}")
            cut_ids.add(c["id"])
            T, saved_U = c["spikes"], c["complete_resources"]
            require(T == sorted(set(T)) and T, f"invalid T in {c['id']}")
            require(all(s in spike_set for s in T), f"nonspike in {c['id']}")
            U = set().union(*(eligibility[s] for s in T))
            require(saved_U == sorted(U), f"saved neighborhood is not complete in {c['id']}")
            d, cap = sum(demand[s] for s in T), sum(capacity[r] for r in U)
            require((c["demand"], c["capacity"], c["slack"], c["spike_count"], c["resource_count"]) ==
                    (d, cap, cap - d, len(T), len(U)), f"cut arithmetic mismatch in {c['id']}")
            if c["kind"] == "exact_anchored_minimum":
                a = c["anchor"]
                require(isinstance(a, int) and a in T and a not in anchored_cut_values,
                        f"bad anchored cut {c['id']}")
                anchored_cut_values[a] = cap - d
                checked_claim = (
                    f"Independently certified exact minimum slack {cap-d} among all demand subsets "
                    f"containing anchor {a}, from a matching feasible augmentation and complete-neighborhood cut."
                )
            else:
                require(c["anchor"] is None, f"unexpected anchor on non-anchored cut {c['id']}")
                if c["kind"] == "global_exact_witness":
                    checked_claim = (
                        "Independently checked complete-neighborhood slack-8 witness; the checked all-anchor "
                        "+8 allocation family supplies the matching global lower bound for every nonempty subset."
                    )
                elif c["kind"] == "fixed_candidate":
                    checked_claim = (
                        f"Independently checked direct complete-neighborhood evaluation with slack {cap-d}; "
                        "no minimization claim is certified."
                    )
                else:
                    checked_claim = None  # Filled only after binding to an independently recomputed optimum.

            rank = [spike_rank[s] for s in T]
            runs = 1 + sum(rank[i] != rank[i-1] + 1 for i in range(1, len(rank)))
            run_bounds = []
            run_start = 0
            for i in range(1, len(rank) + 1):
                if i == len(rank) or rank[i] != rank[i-1] + 1:
                    run_bounds.append([T[run_start], T[i-1]])
                    run_start = i
            min_rank, max_rank = rank[0], rank[-1]
            resource_ranks = [resource_rank[r] for r in sorted(U)]
            resource_convex = bool(resource_ranks) and resource_ranks[-1] - resource_ranks[0] + 1 == len(resource_ranks)

            local = DSU(len(T))
            first_on_resource = {}
            for i, s in enumerate(T):
                for r in eligibility[s]:
                    if r in first_on_resource:
                        local.union(i, first_on_resource[r])
                    else:
                        first_on_resource[r] = i
            incidence_components = len({local.find(i) for i in range(len(T))})

            hulls = sorted((min(eligibility[s]), max(eligibility[s])) for s in T if eligibility[s])
            hull_components = 0
            hull_end = None
            for lo, hi in hulls:
                if hull_end is None or lo > hull_end:
                    hull_components += 1
                    hull_end = hi
                else:
                    hull_end = max(hull_end, hi)

            boundary_resources = []
            private_resources = []
            outside_touching = set()
            Tset = set(T)
            for r in U:
                outside = [s for s in resource_incidence[r] if s not in Tset]
                if outside:
                    boundary_resources.append(r)
                    outside_touching.update(outside)
                else:
                    private_resources.append(r)
            boundary_resources.sort()
            private_resources.sort()
            outside_touching_sorted = sorted(outside_touching)
            checked_record = {
                "id": c["id"], "kind": c["kind"], "slack": cap-d,
                "spike_count": len(T), "resource_count": len(U),
                "spike_min": T[0], "spike_max": T[-1],
                "resource_min": min(U) if U else None, "resource_max": max(U) if U else None,
                "global_spike_rank_min": min_rank, "global_spike_rank_max": max_rank,
                "global_spike_rank_runs": runs,
                "is_consecutive_global_spike_rank_interval": runs == 1,
                "preceding_global_spike": spikes[min_rank-1] if min_rank else None,
                "following_global_spike": spikes[max_rank+1] if max_rank+1 < len(spikes) else None,
                "induced_exact_incidence_components": incidence_components,
                "induced_support_hull_overlap_components": hull_components,
                "complete_neighborhood_convex_in_global_resource_order": resource_convex,
                "boundary_resources_shared_with_outside_spikes": len(boundary_resources),
                "private_resources_within_cut": len(private_resources),
                "outside_spikes_touching_neighborhood_count": len(outside_touching),
                "outside_spike_min": min(outside_touching) if outside_touching else None,
                "outside_spike_max": max(outside_touching) if outside_touching else None,
                "checked_claim": checked_claim,
            }
            cut_records.append(checked_record)
            cut_report_by_id[c["id"]] = checked_record
            if c["kind"] == "exact_temporal_interval_minimum":
                prefix = "temporal_ge_"
                require(c["id"].startswith(prefix) and c["id"][len(prefix):].isdigit(),
                        f"invalid temporal cut id {c['id']}")
                threshold = int(c["id"][len(prefix):])
                require(c["categories"] == [f"all_temporal_intervals_min_spike_count_ge_{threshold}"],
                        f"temporal category/id mismatch in {c['id']}")
                require(runs == 1, f"temporal cut is not consecutive in {c['id']}")
                temporal_cut_bindings.append({
                    "id": c["id"], "threshold": threshold, "spikes": T,
                    "start": T[0], "end": T[-1], "slack": cap-d,
                    "demand": d, "capacity": cap, "resource_count": len(U),
                })
            enriched = dict(c)
            enriched["producer_claim_for_provenance_only"] = enriched.pop("claim")
            enriched["claim"] = checked_claim
            enriched.update({
                "spike_demands": [[s, demand[s]] for s in T],
                "resource_capacities": [[r, capacity[r]] for r in sorted(U)],
                "spike_time_min": T[0], "spike_time_max": T[-1],
                "resource_time_min": min(U) if U else None,
                "resource_time_max": max(U) if U else None,
                "global_spike_rank_min": min_rank,
                "global_spike_rank_max": max_rank,
                "temporal_rank_runs": run_bounds,
                "preceding_global_spike": spikes[min_rank-1] if min_rank else None,
                "following_global_spike": spikes[max_rank+1] if max_rank+1 < len(spikes) else None,
                "boundary_resources_shared_with_outside_spikes": boundary_resources,
                "private_resources_within_cut": private_resources,
                "outside_spikes_touching_neighborhood": outside_touching_sorted,
                "induced_exact_incidence_components": incidence_components,
                "induced_support_hull_overlap_components": hull_components,
                "complete_neighborhood_convex_in_global_resource_order": resource_convex,
            })
            enriched_cut_records.append(enriched)
            enriched_cut_by_id[c["id"]] = enriched

    require(len([x for x in cut_records if x["kind"] == "global_exact_witness"]) == 1,
            "expected exactly one global witness")
    require("global_singleton_witness" in cut_ids, "missing global upper witness")
    global_witness = next(x for x in cut_records if x["id"] == "global_singleton_witness")
    require(global_witness["slack"] == 8, "global upper witness is not slack 8")

    seeded_index, seeded_lines = check_signed_allocations(
        SEEDED, SEEDED_INDEX, "seeded", set(anchored_cut_values), anchored_cut_values)

    singleton_slack = {s: sum(capacity[r] for r in eligibility[s]) - demand[s] for s in spikes}
    singleton_minimum = min(singleton_slack.values())
    singleton_minimizers = [s for s in spikes if singleton_slack[s] == singleton_minimum]
    require(singleton_minimum == 8 and 1472 in singleton_minimizers,
            "independent singleton scan disagrees with global witness")

    # Directly audit the interval table and independently recompute every reported
    # optimum with a block-decomposed range-add/range-min implementation.
    interval_rows = []
    interval_thresholds_seen = set()
    interval_threshold_order = []
    with INTERVALS.open(newline="") as f:
        reader = csv.DictReader(f, delimiter="\t")
        expected_header = ["minimum_spike_count", "slack", "start_spike", "end_spike",
                           "actual_spike_count", "demand", "capacity", "resource_count"]
        require(reader.fieldnames == expected_header, "wrong interval table header")
        for row in reader:
            z = {k: int(v) for k, v in row.items()}
            q = z["minimum_spike_count"]
            require(q in EXPECTED_INTERVAL_THRESHOLDS, f"unexpected interval threshold {q}")
            require(q not in interval_thresholds_seen, f"duplicate interval threshold {q}")
            interval_thresholds_seen.add(q)
            interval_threshold_order.append(q)
            require(z["start_spike"] in spike_rank and z["end_spike"] in spike_rank,
                    f"interval endpoint is not a spike at threshold {q}")
            l, h = spike_rank[z["start_spike"]], spike_rank[z["end_spike"]]
            require(l <= h, f"reversed interval endpoints at threshold {q}")
            T = spikes[l:h+1]
            U = set().union(*(eligibility[s] for s in T))
            d, cap = sum(demand[s] for s in T), sum(capacity[r] for r in U)
            require(z["actual_spike_count"] == len(T), f"interval cardinality field mismatch at threshold {q}")
            require(len(T) >= q, f"interval violates minimum cardinality at threshold {q}")
            require((z["demand"], z["capacity"], z["slack"], z["resource_count"]) ==
                    (d, cap, cap-d, len(U)), f"interval direct check failed at threshold {q}")
            interval_rows.append(z)
    require(tuple(interval_threshold_order) == EXPECTED_INTERVAL_THRESHOLDS,
            "interval table has missing, duplicate, extra, or out-of-order thresholds")

    pref = [0]
    for s in spikes:
        pref.append(pref[-1] + demand[s])
    audit_tree = SqrtRangeMin([-pref[h+1] for h in range(len(spikes))])
    next_occurrence = {r: len(spikes) for r in resources}
    targets = list(EXPECTED_INTERVAL_THRESHOLDS)
    audit_best = {q: (10**30, 10**30, 10**30) for q in targets}
    for l in range(len(spikes)-1, -1, -1):
        for r in eligibility[spikes[l]]:
            old = next_occurrence[r]
            audit_tree.add(l, old-1, capacity[r])
            next_occurrence[r] = l
        for q in targets:
            lo = l + q - 1
            if lo < len(spikes):
                v, h = audit_tree.query(lo, len(spikes)-1)
                audit_best[q] = min(audit_best[q], (pref[l] + v, spikes[l], spikes[h]))
    for z in interval_rows:
        require(audit_best[z["minimum_spike_count"]] ==
                (z["slack"], z["start_spike"], z["end_spike"]),
                f"independent interval optimum mismatch at threshold {z['minimum_spike_count']}")

    # Bind every retained temporal JSONL record to the canonical independently
    # recomputed optimum.  The producer deduplicates identical endpoint pairs
    # (thresholds 128 and 256 currently tie), so endpoint-pair coverage is exact
    # while one retained record may certify multiple table thresholds.
    interval_by_q = {z["minimum_spike_count"]: z for z in interval_rows}
    thresholds_by_pair = defaultdict(list)
    for z in interval_rows:
        thresholds_by_pair[(z["start_spike"], z["end_spike"])].append(z["minimum_spike_count"])
    expected_temporal_pairs = set(thresholds_by_pair)
    seen_temporal_pairs = set()
    seen_temporal_thresholds = set()
    for binding in temporal_cut_bindings:
        q = binding["threshold"]
        require(q in interval_by_q, f"temporal cut has unreported threshold {q}")
        require(q not in seen_temporal_thresholds, f"duplicate temporal cut threshold {q}")
        seen_temporal_thresholds.add(q)
        z = interval_by_q[q]
        pair = (binding["start"], binding["end"])
        require(pair == (z["start_spike"], z["end_spike"]),
                f"temporal cut endpoints are not canonical at threshold {q}")
        require(pair not in seen_temporal_pairs, f"duplicate retained temporal endpoint pair {pair}")
        seen_temporal_pairs.add(pair)
        l, h = spike_rank[binding["start"]], spike_rank[binding["end"]]
        expected_spikes = spikes[l:h+1]
        require(binding["spikes"] == expected_spikes,
                f"temporal cut is not the complete consecutive spike block at threshold {q}")
        require(len(binding["spikes"]) == z["actual_spike_count"] and len(binding["spikes"]) >= q,
                f"temporal cut cardinality mismatch at threshold {q}")
        require((binding["slack"], binding["demand"], binding["capacity"], binding["resource_count"]) ==
                (z["slack"], z["demand"], z["capacity"], z["resource_count"]),
                f"temporal cut arithmetic/slack mismatch at threshold {q}")
        certified_thresholds = thresholds_by_pair[pair]
        require(q == min(certified_thresholds),
                f"temporal dedup record does not use first threshold for endpoint pair {pair}")
        q_text = ", ".join(str(x) for x in certified_thresholds)
        checked_claim = (
            f"Independently recomputed exact minimum slack {z['slack']} over every consecutive global-spike "
            f"block satisfying minimum spike-count threshold(s) {q_text}; canonical lexicographic "
            f"(slack,start,end) witness is [{z['start_spike']},{z['end_spike']}]."
        )
        cut_report_by_id[binding["id"]]["checked_claim"] = checked_claim
        cut_report_by_id[binding["id"]]["certified_minimum_spike_count_thresholds"] = certified_thresholds
        enriched_cut_by_id[binding["id"]]["claim"] = checked_claim
        enriched_cut_by_id[binding["id"]]["certified_minimum_spike_count_thresholds"] = certified_thresholds
    require(seen_temporal_pairs == expected_temporal_pairs,
            "retained temporal cuts do not exactly cover distinct canonical table endpoint pairs")
    require(seen_temporal_thresholds == {min(qs) for qs in thresholds_by_pair.values()},
            "retained temporal cuts have missing or extra canonical dedup thresholds")
    require(all(c["checked_claim"] is not None for c in cut_records),
            "a retained cut lacks checker-generated claim text")

    # Full-horizon incidence-overlap structure, with every spike and every resource.
    spike_pos = {s: i for i, s in enumerate(spikes)}
    global_dsu = DSU(len(spikes))
    for inc in resource_incidence.values():
        if inc:
            u = spike_pos[inc[0]]
            for s in inc[1:]:
                global_dsu.union(u, spike_pos[s])
    component_sizes = defaultdict(int)
    for i in range(len(spikes)):
        component_sizes[global_dsu.find(i)] += 1

    # A small exact witness that supports are neither laminar nor interval-convex.
    e16, e24 = set(eligibility[16]), set(eligibility[24])
    require(e16 & e24 and e16 - e24 and e24 - e16, "16/24 support crossing witness failed")
    rlo, rhi = resources.index(min(e24)), resources.index(max(e24))
    holes24 = [r for r in resources[rlo:rhi+1] if r not in e24]
    require(holes24, "24 support unexpectedly convex")

    summary = json.loads(SUMMARY.read_text())
    expected_summary_keys = {
        "schema_version", "input", "horizon", "spikes", "resources", "eligibility_edges",
        "total_demand", "total_physical_capacity", "infinite_arc_capacity", "base_max_flow",
        "base_nonzero_allocation_edges", "empty_set_slack", "global_nonempty_minimum_slack",
        "global_upper_witness_spike", "global_upper_witness_demand", "global_upper_witness_capacity",
        "global_lower_certificate_method", "anchor_certificates", "anchor_adjustment_lines",
        "anchor_adjustment_l1_total", "maximum_anchor_adjustment_count",
        "spikes_reaching_sink_in_base_positive_residual", "zero_slack_nonempty_set_exists",
        "eligibility_overlap_components", "largest_eligibility_overlap_component",
        "anchored_seed_count", "seeded_primal_adjustment_lines", "minimum_over_seeded_anchored_cuts",
        "maximum_seeded_cut_spike_count", "temporal_interval_global_minimum",
        "temporal_interval_minimum_with_at_least_two_spikes", "timing_seconds",
    }
    require(set(summary) == expected_summary_keys, "producer summary has missing or extra top-level fields")
    summary_field_status = {}

    def validate_summary_field(path: str, actual, expected, basis: str) -> None:
        require(actual == expected, f"summary field mismatch: {path}")
        summary_field_status[path] = {"status": "independently_validated", "basis": basis}

    def label_summary_field(path: str, actual, status: str, basis: str) -> None:
        summary_field_status[path] = {"status": status, "value": actual, "basis": basis}

    global_raw = enriched_cut_by_id["global_singleton_witness"]
    first_singleton_minimizer = min(singleton_minimizers)
    anchored_records = [x for x in cut_records if x["kind"] == "exact_anchored_minimum"]
    row_q1, row_q2 = interval_by_q[1], interval_by_q[2]
    independently_validated_summary = {
        "schema_version": (1, "checker-enforced producer schema version"),
        "input": (str(INPUT), "exact checked input path"),
        "horizon": (N, "independently parsed sequential input"),
        "spikes": (len(spikes), "independently classified input rows"),
        "resources": (len(resources), "independently classified nonroot input rows"),
        "eligibility_edges": (edge_count, "independently reconstructed complete eligibility"),
        "total_demand": (total_demand, "independently summed spike demands"),
        "total_physical_capacity": (total_capacity, "independently summed shared resource capacities"),
        "infinite_arc_capacity": (total_demand + total_capacity + 1, "independently recomputed safe strict bound"),
        "base_max_flow": (base_row_value, "independently checked saturating allocation value"),
        "base_nonzero_allocation_edges": (len(base_alloc), "independently parsed positive base edges"),
        "empty_set_slack": (0, "definition: empty demand and neighborhood sums"),
        "global_nonempty_minimum_slack": (8, "checked singleton upper witness and every-anchor +8 allocations"),
        "global_upper_witness_spike": (first_singleton_minimizer, "exhaustive singleton scan with physical-index tie break"),
        "global_upper_witness_demand": (demand[first_singleton_minimizer], "independently reconstructed witness demand"),
        "global_upper_witness_capacity": (sum(capacity[r] for r in eligibility[first_singleton_minimizer]),
                                           "independently reconstructed complete witness neighborhood"),
        "global_lower_certificate_method": (
            "one independently checkable feasible allocation with anchor demand raised by K for every spike anchor",
            "exact method string plus independently checked implementation of every listed allocation"),
        "anchor_certificates": (len(anchor_index), "index/certificate group coverage checked against every spike"),
        "anchor_adjustment_lines": (anchor_lines, "all signed certificate rows independently parsed"),
        "anchor_adjustment_l1_total": (sum(x["l1_adjustment"] for x in anchor_index.values()),
                                        "sum of independently reconciled per-anchor L1 totals"),
        "maximum_anchor_adjustment_count": (max(x["nonzero_adjustments"] for x in anchor_index.values()),
                                             "maximum of independently reconciled per-anchor row counts"),
        "zero_slack_nonempty_set_exists": (False, "global nonempty slack lower bound 8"),
        "eligibility_overlap_components": (len(component_sizes), "independently rebuilt complete incidence overlap graph"),
        "largest_eligibility_overlap_component": (max(component_sizes.values()),
                                                   "independently rebuilt complete incidence overlap graph"),
        "anchored_seed_count": (len(seeded_index), "seed index/certificate/cut anchor sets reconciled"),
        "seeded_primal_adjustment_lines": (seeded_lines, "all seeded signed certificate rows parsed"),
        "minimum_over_seeded_anchored_cuts": (min(anchored_cut_values.values()),
                                               "all retained complete-neighborhood cut slacks recomputed"),
        "maximum_seeded_cut_spike_count": (max(x["spike_count"] for x in anchored_records),
                                            "all retained anchored memberships checked"),
    }
    for field, (expected, basis) in independently_validated_summary.items():
        validate_summary_field(field, summary[field], expected, basis)

    residual_diagnostic = summary["spikes_reaching_sink_in_base_positive_residual"]
    require(isinstance(residual_diagnostic, int) and 0 <= residual_diagnostic <= len(spikes),
            "invalid residual-reachability diagnostic")
    label_summary_field(
        "spikes_reaching_sink_in_base_positive_residual", residual_diagnostic,
        "producer_internal_diagnostic_not_directly_reconstructed",
        "range and type checked only; certificate validity and global lower bound do not rely on this producer diagnostic",
    )

    temporal_summary_specs = {
        "temporal_interval_global_minimum": (row_q1, 1),
        "temporal_interval_minimum_with_at_least_two_spikes": (row_q2, 2),
    }
    for field, (z, q) in temporal_summary_specs.items():
        actual = summary[field]
        require(set(actual) == {"slack", "start", "end", "spike_count"},
                f"wrong nested schema in summary field {field}")
        for subfield, expected in {
            "slack": z["slack"], "start": z["start_spike"], "end": z["end_spike"],
            "spike_count": z["actual_spike_count"],
        }.items():
            validate_summary_field(
                f"{field}.{subfield}", actual[subfield], expected,
                f"independent exhaustive temporal-interval audit at minimum spike count {q}",
            )

    timing = summary["timing_seconds"]
    expected_timing_keys = {"parse_and_eligibility", "base_flow", "all_anchor_certificates",
                            "analysis_and_seeded_cuts", "total"}
    require(set(timing) == expected_timing_keys, "wrong producer timing schema")
    for field in sorted(expected_timing_keys):
        value = timing[field]
        require(isinstance(value, (int, float)) and math.isfinite(value) and value >= 0,
                f"invalid producer timing value {field}")
        label_summary_field(
            f"timing_seconds.{field}", value, "producer_telemetry_not_independently_validated",
            "field presence, numeric type, finiteness, and nonnegativity checked; elapsed phase value is producer telemetry",
        )
    phase_sum = sum(timing[k] for k in expected_timing_keys if k != "total")
    require(abs(phase_sum - timing["total"]) <= 1e-3, "producer timing phases do not sum to total")
    expected_summary_leaf_count = (len(expected_summary_keys) - 3) + 4 + 4 + 5
    require(len(summary_field_status) == expected_summary_leaf_count,
            "not every producer summary leaf field was validated or explicitly labeled")

    elapsed = time.monotonic() - started
    report = {
        "status": "PASS",
        "acceptance_history": {
            "prior_state": "INCOMPLETE_ACCEPTANCE",
            "prior_state_detail": (
                "An earlier checker PASS established the core allocations, cut arithmetic, and independently "
                "recomputed interval table, but did not bind temporal JSONL claim metadata to that table and "
                "did not account for every producer-summary field."
            ),
            "review_findings_resolved_in_this_run": [
                "exact ordered threshold set enforced with duplicate, missing, extra, endpoint, cardinality, and arithmetic rejection",
                "every retained temporal JSONL record bound to its independently recomputed canonical optimum and distinct endpoint-pair coverage",
                "checker-generated claims replace producer claims in enriched certificates while producer wording is retained only as provenance",
                "every producer-summary leaf field independently validated or explicitly labeled as unverified producer telemetry/diagnostic",
            ],
            "current_state": "COMPLETE_CHECKER_ACCEPTANCE_AFTER_THIS_PASS",
        },
        "checker": {"implementation": str(Path(__file__)), "python": sys.version,
                    "platform": platform.platform(), "elapsed_seconds": elapsed},
        "input": {"path": str(INPUT), "sha256": sha256(INPUT), "bytes": INPUT.stat().st_size,
                  "horizon": N},
        "model": {
            "spikes": len(spikes), "resources": len(resources), "eligibility_edges": edge_count,
            "total_demand": total_demand, "total_capacity": total_capacity,
            "eligibility": "resource j>=2, a_j<3, and j in V_n or in V_k for at least one k in V_n; physical j deduplicated",
            "root_excluded": True,
        },
        "global_certificate": {
            "base_allocation_value": total_demand,
            "base_nonzero_edges": len(base_alloc),
            "all_anchor_count": len(anchor_index),
            "all_anchor_adjustment_lines": anchor_lines,
            "extra_value_checked_for_every_anchor": 8,
            "augmented_total_value_checked_for_every_anchor": total_demand + 8,
            "upper_witness_slack": 8,
            "conclusion": "exact global minimum over nonempty demand subsets is 8",
            "logic": "each nonempty subset contains an anchor; its canonical Hall cut bounds that anchor's feasible extra flow from above",
        },
        "seeded_anchored_primal_dual_checks": {
            "anchors": len(seeded_index), "adjustment_lines": seeded_lines,
            "statement": "for each retained anchored cut, a feasible allocation of value D+cut_slack and the complete-neighborhood cut of that slack were both checked",
        },
        "retained_cuts": {
            "count": len(cut_records),
            "raw_membership_certificates": str(CUTS),
            "enriched_weight_boundary_certificates": str(ENRICHED_CUTS),
            "all_complete_neighborhoods_and_arithmetic_checked": True,
            "slack_8_records_retained": sum(x["slack"] == 8 for x in cut_records),
            "all_slack_8_minimizers_enumerated": False,
            "records": cut_records,
        },
        "exhaustive_singleton_subdomain": {
            "minimum_slack": singleton_minimum,
            "minimizer_count": len(singleton_minimizers),
            "minimizer_spikes": singleton_minimizers,
            "scope_limit": "all singleton demand subsets only; this is not an enumeration of all global minimizers",
        },
        "temporal_intervals": {
            "definition": "all spike vertices whose endpoint indices lie from a spike endpoint l through a spike endpoint r, equivalently a consecutive block in the globally increasing spike list",
            "exact_ordered_threshold_set": list(EXPECTED_INTERVAL_THRESHOLDS),
            "threshold_rows_unique_complete_and_directly_checked": True,
            "all_reported_threshold_optima_independently_recomputed": True,
            "canonical_tie_break": "lexicographic (slack,start_spike,end_spike)",
            "retained_temporal_json_records": len(temporal_cut_bindings),
            "distinct_canonical_endpoint_pairs": len(expected_temporal_pairs),
            "temporal_json_claims_bound_to_recomputed_optima": True,
            "producer_duplicate_endpoint_policy_checked": "one record at first threshold; one record may certify all table thresholds sharing that endpoint pair",
            "rows": interval_rows,
        },
        "producer_summary_audit": {
            "summary_path": str(SUMMARY),
            "top_level_schema_exact": True,
            "every_leaf_field_accounted_for": True,
            "field_status": summary_field_status,
        },
        "structure": {
            "full_horizon_exact_incidence_overlap_component_count": len(component_sizes),
            "component_sizes": sorted(component_sizes.values(), reverse=True),
            "crossing_support_witness": {"spikes": [16, 24], "intersection": sorted(e16 & e24),
                                         "only_16": sorted(e16-e24), "only_24": sorted(e24-e16)},
            "nonconvex_support_witness": {"spike": 24, "support": sorted(e24),
                                           "missing_resources_between_extrema": holes24},
            "interpretation_limit": "finite fixed-input observations; no laminar, interval, or universal characterization inferred",
        },
        "certificate_encoding": {
            "base": "positive allocation entries (spike,resource,amount); omitted eligibility edges carry zero",
            "signed_rerouting": "within each anchor group, delta is added to the base allocation on that eligibility edge; negative values cancel base flow and positive values reroute/add flow",
            "checks": "eligibility, edge nonnegativity, every row total, every shared physical-resource capacity, total value, group coverage, counts, and L1 totals",
        },
    }
    # Acceptance outputs are emitted only after every input/certificate/table/
    # summary/structural validation above has succeeded.
    enriched_text_parts = []
    for c in enriched_cut_records:
        require(c["claim"] is not None, f"missing checked enriched claim for {c['id']}")
        enriched_text_parts.append(json.dumps(c, separators=(",", ":"), sort_keys=True))
    ENRICHED_CUTS.write_text("\n".join(enriched_text_parts) + "\n")
    REPORT.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": "PASS", "report": str(REPORT), "elapsed_seconds": elapsed,
                      "cuts": len(cut_records), "anchors": len(anchor_index)}, sort_keys=True))


if __name__ == "__main__":
    main()
