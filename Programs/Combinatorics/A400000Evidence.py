#!/usr/bin/env python3
"""Independent literal A400000 ADT2 bounded-certificate validator.

One-based labels throughout this module; prefix[n-1] is a_n. Visibility uses
weak <=, counts every indexed collinear source, and directly evaluates EVERY
intermediate inequality (even after a blocker) on the core correctness path.
No producer hull, thresholds, route multiplicities or matching code is used.

Default CLI checks the retained 112-term canonical certificate, all selected
fans, every h=0..a_n, complete unrestricted two-edge neighborhoods, all 128
Hall subsets and seven frozen-network single-deletion peeling orders. This
refutes completeness of private peeling, NOT Hall or the canonical budget.
--extras additionally checks bounded source-backed hull/seed examples and
restricted-relay counterexamples. It does not certify canonical leastness of
the 4045-term retained terrain: that larger provenance is historical.

Candidate bound used for canonical root zero: visibility indicators and F(h)
are nondecreasing and 0<=F(h)<=n-1. Starting h=0, iteration h<-F(h) is bounded
and nondecreasing. If F(h)=b>h, each q in [h,b) has F(q)>=b>q. Thus iteration
reaches a least fixed point <=n-1, without assuming F(n-1)=n-1. The validator
checks ALL smaller integer trials rather than using this shortcut.

Import is inert. Parsing, pure predicates and certificate checks are separate.
Large historical matching source/identity/contracts: A400000LargeEvidence.json.
No finite validation here is a Lean proof or universal ADT2 theorem.
"""
from __future__ import annotations

import argparse
import itertools
import json
import math
from pathlib import Path

BASE = Path(__file__).resolve().parent
PRIVATE_FILE = BASE / "A400000ADT2PrivatePeeling.json"
DATA_FILE = BASE / "A400000EvidenceData.json"


class CertificateError(ValueError):
    """Malformed or mathematically false certificate."""


def require(condition, message):
    if not condition:
        raise CertificateError(message)


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, f"duplicate JSON key: {key}")
        result[key] = value
    return result


def load_json(path):
    def invalid_constant(value):
        raise CertificateError(f"nonfinite JSON constant: {value}")
    with open(path, encoding="utf-8") as stream:
        return json.load(stream, object_pairs_hook=unique_object,
                         parse_constant=invalid_constant)


def natural(value, label, minimum=0):
    require(type(value) is int and value >= minimum, f"{label}: expected integer >= {minimum}")
    return value


def integer_list(value, label, minimum=0, increasing=False):
    require(type(value) is list, f"{label}: expected list")
    for item in value:
        natural(item, label, minimum)
    if increasing:
        require(all(a < b for a, b in zip(value, value[1:])), f"{label}: repeated/unordered vertex")
    return value


def exact(actual, expected, label):
    """Type-sensitive equality, so True cannot masquerade as integer one."""
    require(type(actual) is type(expected), f"{label}: wrong type")
    if isinstance(expected, dict):
        require(actual.keys() == expected.keys(), f"{label}: missing/extra keys")
        for key in expected:
            exact(actual[key], expected[key], f"{label}.{key}")
    elif isinstance(expected, list):
        require(len(actual) == len(expected), f"{label}: wrong length")
        for i, value in enumerate(expected):
            exact(actual[i], value, f"{label}[{i}]")
    else:
        require(actual == expected, f"{label}: incorrect value")


def validate_prefix(prefix):
    integer_list(prefix, "prefix")
    require(bool(prefix), "prefix must contain its root")
    return prefix


# Pure original geometry: no parsing, mutation or producer assumptions.
def visible(prefix, source, endpoint, trial):
    ok = True
    for k in range(source + 1, endpoint):
        if ((endpoint-source)*prefix[k-1] >
                (endpoint-k)*prefix[source-1] + (k-source)*trial):
            ok = False
    return ok


def fan(prefix, endpoint, trial):
    return [j for j in range(1, endpoint) if visible(prefix, j, endpoint, trial)]


def fan_with_blocker_exit(prefix, endpoint, trial):
    """Exact selected-geometry diagnostic; stop ONLY at a genuine blocker.

    Unlike core fan(), this does not count comparisons after a blocker. It is
    used solely for larger optional restricted cuts, never core leastness.
    """
    return [j for j in range(1, endpoint) if all(
        (endpoint-j)*prefix[k-1] <=
        (endpoint-k)*prefix[j-1] + (k-j)*trial
        for k in range(j+1, endpoint))]


def eligible(prefix, fans, endpoint, relay_min=None):
    """Complete physical-resource union. relay_min=None permits ANY height."""
    routes = set(fans[endpoint])
    for relay in fans[endpoint]:
        if relay_min is None or prefix[relay-1] >= relay_min:
            routes.update(fans[relay])
    return {j for j in routes if j >= 2 and prefix[j-1] < 3}


def neighborhood(sets, events):
    return set().union(*(sets[n] for n in events))


def capacity(prefix, resources):
    return sum(3-prefix[j-1] for j in resources)


def private_resources(sets, events, event):
    return sets[event] - neighborhood(sets, set(events)-{event})


def peeling_order(prefix, sets, events):
    """Frozen incidence; delete one least-label eligible event per update."""
    remaining = set(events)
    result = []
    while remaining:
        choices = [n for n in sorted(remaining)
                   if capacity(prefix, private_resources(sets, remaining, n)) >= prefix[n-1]-3]
        if not choices:
            break
        n = choices[0]
        resources = private_resources(sets, remaining, n)
        result.append({"event": n, "demand": prefix[n-1]-3,
                       "private_resources": sorted(resources),
                       "private_capacity": capacity(prefix, resources)})
        remaining.remove(n)
    return result, remaining


def literal_history(prefix, least_endpoints=None):
    """Validate selected equality everywhere; all trials at requested endpoints.

    None requests full historical leastness. An explicit subset permits the
    nonleast-branch example to validate just its exact continuation.
    """
    validate_prefix(prefix)
    targets = set(range(2, len(prefix)+1)) if least_endpoints is None else set(least_endpoints)
    fans = {1: []}
    rows = {}
    for n in range(2, len(prefix)+1):
        height = prefix[n-1]
        require(height <= n-1, f"height exceeds finite canonical candidate bound at {n}")
        fans[n] = fan(prefix, n, height)
        require(len(fans[n]) == height, f"selected equality fails at {n}")
        if n in targets:
            rows[n] = [[h, len(fan(prefix, n, h))] for h in range(height+1)]
            require(all(count > h for h, count in rows[n][:-1]), f"leastness fails at {n}")
    return fans, rows


def check_private_certificate(data):
    require(type(data) is dict, "private certificate must be object")
    expected_keys = {'claim_refuted', 'not_refuted', 'scope', 'events', 'prefix',
        'all_selected_fans', 'all_trial_counts', 'demands', 'eligibility',
        'resource_capacities', 'private_capacities', 'demand', 'capacity',
        'single_deletion_elimination_certificates', 'all128_subset_Hall_certificates', 'seconds'}
    require(data.keys() == expected_keys, "private certificate missing/extra fields")
    prefix = validate_prefix(data['prefix'])
    require(len(prefix) == 112 and prefix[0] == 0, "expected complete root-zero 112 prefix")
    events = integer_list(data['events'], 'events', 2, True)
    exact(events, [43, 48, 91, 96, 104, 107, 112], 'events')
    fans, rows = literal_history(prefix)
    exact(data['all_selected_fans'], {str(n): v for n, v in fans.items()}, 'all_selected_fans')
    exact(data['all_trial_counts'], {str(n): v for n, v in rows.items()}, 'all_trial_counts')
    sets = {n: eligible(prefix, fans, n) for n in events}
    union = neighborhood(sets, events)
    demands = {str(n): prefix[n-1]-3 for n in events}
    require(all(x > 0 for x in demands.values()), "nonspike demand")
    exact(data['demands'], demands, 'demands')
    exact(data['eligibility'], {str(n): sorted(sets[n]) for n in events}, 'eligibility')
    exact(data['resource_capacities'], {str(j): 3-prefix[j-1] for j in sorted(union)}, 'resource_capacities')
    priv = {str(n): capacity(prefix, private_resources(sets, events, n)) for n in events}
    exact(data['private_capacities'], priv, 'private_capacities')
    require(all(priv[str(n)] < demands[str(n)] for n in events), 'private failure absent')
    exact(data['demand'], sum(demands.values()), 'demand')
    exact(data['capacity'], capacity(prefix, union), 'capacity')
    deletions = {}
    for removed in events:
        order, core = peeling_order(prefix, sets, set(events)-{removed})
        require(not core, f"single deletion {removed} does not peel")
        deletions[str(removed)] = order
    exact(data['single_deletion_elimination_certificates'], deletions, 'single_deletion_elimination_certificates')
    subsets = []
    for size in range(len(events)+1):
        for subset in itertools.combinations(events, size):
            dd = sum(demands[str(n)] for n in subset)
            cc = capacity(prefix, neighborhood(sets, subset))
            require(dd <= cc, f"Hall fails for {subset}")
            subsets.append({'events': list(subset), 'demand': dd, 'capacity': cc, 'deficiency': dd-cc})
    exact(data['all128_subset_Hall_certificates'], subsets, 'all128_subset_Hall_certificates')
    exact(data['scope'], {'independently_regenerated_N': 112,
        'all_original_weak_cross_products': True, 'every_lower_trial_excluded': True,
        'prefix_matches_discovery': True}, 'scope')
    exact(data['claim_refuted'], 'Every nonempty canonical spike family has an event with enough private eligible capacity to pay its demand.', 'claim_refuted')
    exact(data['not_refuted'], 'Full ADT2 Hall: all128 subsets of this family satisfy it.', 'not_refuted')
    seconds = data['seconds']
    require(type(seconds) in (float, int) and math.isfinite(seconds) and seconds >= 0, 'invalid historical timing')
    return {'N': len(prefix), 'selected_fans': len(fans),
            'trials': sum(map(len, rows.values())),
            'lower_trials': sum(len(r)-1 for r in rows.values()),
            'subsets': len(subsets), 'demand': sum(demands.values()),
            'capacity': capacity(prefix, union), 'private_failure': True,
            'single_deletions_peel': len(deletions)}


def check_small_geometry(prefix):
    fans, _ = literal_history(prefix[:32])
    sets = {n: eligible(prefix, fans, n) for n in (16, 24, 27, 32)}
    exact(sorted(sets[16]), [2,3,4,5,6,7,9,10,11,13,14,15], 'E16')
    exact(sorted(sets[24]), [2,4,6,9,10,13,14,15,18,19,21,23], 'E24')
    require(sets[16] & sets[24] and sets[16]-sets[24] and sets[24]-sets[16], 'supports not crossing')
    require(all(15 in sets[n] for n in sets), 'resource15 repeat eligibility')
    require(18 in sets[24] and 18 not in sets[27] and 18 in sets[32], 'resource18 holes')
    exact([n for n in range(16,33) if 15 in fans[n]], [16], 'observed child15')
    # Terminality beyond32 is a separate analytic theorem, not asserted by this check.
    terrain = [0,1,2]  # deletion of one-based vertex2 from canonical [0,1,1,2]
    require(len(fan(terrain,3,2)) == 2 and len(fan(terrain,3,1)) == 1, 'terrain deletion witness')
    direct48 = {j for j in fan(prefix,48,prefix[47]) if j>=2 and prefix[j-1]<3}
    require(prefix[47]-3==8 and capacity(prefix,direct48)==7,'direct-only counterexample')
    return {'crossing': [16,24], 'resource15_observed_horizon': 32,
            'resource18_membership': [24,32], 'terrain_deletion_nonleast': True,
            'direct_only48_demand':8,'direct_only48_capacity':7}


def strict_hull(prefix):
    hull = []
    for t in range(len(prefix)):
        while len(hull) >= 2:
            r, s = hull[-2:]
            cross = (s-r)*(prefix[t]-prefix[r]) - (prefix[s]-prefix[r])*(t-r)
            if cross < 0:
                break
            hull.pop()
        hull.append(t)
    return hull


def c4(prefix, r, s):
    return 3*(s-r)-1-sum(prefix[r+1:s+1])-prefix[s]+prefix[r]


def check_extra_certificates(data):
    require(data['schema'] == 'A400000-evidence-data-v1', 'wrong extra schema')
    prefix = validate_prefix(data['canonical_prefix_4045'])
    require(len(prefix) == 4045 and prefix[0] == 0, 'wrong larger prefix')
    # Bounded root-zero prefix197: all original lower trials checked afresh.
    fans, _ = literal_history(prefix[:197])
    forest = data['forest196']['rows']
    integer_rows = []
    for row in forest:
        integer_list(row, 'forest row', 1)
        require(len(row) == 3 and row[0] < row[1] <= 196 and row[2] <= 3, 'invalid forest row')
        integer_rows.append(tuple(row))
    require(len(integer_rows) == len(set(integer_rows)) == 494, 'forest duplicates/count')
    claimed = {(u,v) for u,v,_ in integer_rows}
    actual = {(j,n) for n in range(2,197) for j in fans[n]}
    require(claimed == actual and len(claimed) == len(integer_rows), 'forest not complete exact graph')
    for color in (1,2,3):
        parents = list(range(197))
        def root(v):
            while parents[v] != v:
                v = parents[v]
            return v
        for u,v,c in integer_rows:
            if c == color:
                ru,rv = root(u),root(v)
                require(ru != rv, f'cycle in forest {color}')
                parents[ru] = rv
    dense = data['density197']
    vertices = integer_list(dense['U'], 'dense vertices', 1, True)
    actual_dense = [[j,n] for n in vertices for j in vertices if j < n and j in fans[n]]
    exact(sorted(dense['edges']), sorted(actual_dense), 'dense edges')
    exact(dense['heights'], {str(j):prefix[j-1] for j in vertices}, 'dense heights')
    require(len(vertices) == 11 and len(actual_dense) == 31 > 3*(len(vertices)-1), 'density violation absent')
    exact(dense['edge_count'],31,'edge_count')
    exact(dense['prefix196_forest_partition_checked'],True,'forest historical flag')
    exact(dense['prefix196_edges'],494,'forest edges')
    branch = data['branch62_to101']['witness']
    word = validate_prefix(branch['prefix'])
    require(len(word) == 101 and word[:61] == prefix[:61] and word[61] == 15, 'branch prefix')
    bfans, brows = literal_history(word, set(range(2,62)) | set(range(63,102)))
    require(len(fan(word,62,14)) == 15 and len(fan(word,62,15)) == 15
            and len(fan(word,62,2)) == 2, 'nonleast branch class')
    require(all(c4(word[:n],r,s)>=0 for n in range(2,101)
                for r,s in zip(strict_hull(word[:n]),strict_hull(word[:n])[1:])), 'earlier C4 failed')
    hull = strict_hull(word)
    require(any(c4(word,r,s)<0 for r,s in zip(hull,hull[1:])), 'branch C4 failure absent')
    exact(branch['chosen_h'],word[-1],'branch chosen')
    # Original branch witness source arrays use zero-based labels.
    exact(branch['chosen_visible'], [j-1 for j in bfans[101]], 'branch chosen_visible')
    exact(branch['all_lower_current_trials'],
          [{'h':h,'F':len(fan(word,101,h)),'visible':[j-1 for j in fan(word,101,h)]}
           for h in range(word[-1])], 'branch current trials')
    def gaps_at(n):
        return [{'r':r,'s':s,'U':c4(word,r,s),'a_r':word[r],'a_s':word[s]}
                for r,s in zip(strict_hull(word[:n]),strict_hull(word[:n])[1:])]
    for n, stem in [(100,'old'),(101,'new')]:
        exact(branch[stem+'_hull'],strict_hull(word[:n]),'branch '+stem+' hull')
        exact(branch[stem+'_gaps'],gaps_at(n),'branch '+stem+' gaps')
    exact(branch['bad_gaps'],[g for g in gaps_at(101) if g['U']<0],'bad gaps')
    exact(branch['continuation_offset'],39,'continuation_offset')
    exact(branch['violation_t'],100,'violation_t')
    exact(branch['violation_n'],101,'violation_n')
    insertion = branch['branch']
    exact(insertion,{'t':61,'n':62,'h':15,'actual_h':2,
        'F_prev':len(fan(word,62,14)),'F_h':len(fan(word,62,15)),
        'V_prev':[j-1 for j in fan(word,62,14)],'V_h':[j-1 for j in fan(word,62,15)],
        'old_hull':strict_hull(word[:61]),'old_gaps':gaps_at(61),
        'new_hull':strict_hull(word[:62]),'new_gaps':gaps_at(62)},'branch insertion')
    jump_trace = []
    h = 0
    while True:
        vf = fan(word,101,h)
        jump_trace.append({'h':h,'F':len(vf),'visible':[j-1 for j in vf]})
        if len(vf)==h:
            break
        require(len(vf)>h,'invalid jump trace decrease')
        h = len(vf)
    exact(branch['least_jump_trace'],jump_trace,'branch least_jump_trace')
    # Search counters/elapsed in enclosing original source record are retained
    # provenance only, not evidence accepted by this checker.
    # Selected geometry for restricted relay cuts is separate from canonicality.
    memo = {}
    def selected(n):
        if n not in memo:
            memo[n] = fan_with_blocker_exit(prefix,n,prefix[n-1])
            require(len(memo[n])==prefix[n-1],f'restricted selected equality fails at {n}')
        return memo[n]
    require(type(data['restricted_relay_cuts']) is list and len(data['restricted_relay_cuts'])==2,
            'expected two restricted relay records')
    require([r['relay_min'] for r in data['restricted_relay_cuts']]==[4,3],
            'duplicate/reordered restricted relay records')
    restricted_results = []
    for record in data['restricted_relay_cuts']:
        threshold = natural(record['relay_min'], 'relay_min',3)
        require(threshold in (3,4), 'unsupported restricted relay class')
        exact(record['horizon'],1246 if threshold==4 else 4045,'restricted horizon')
        events = integer_list(record['events'], 'restricted events',2,True)
        require(bool(events) and max(events)==record['horizon'],'restricted endpoint coverage')
        resources = set()
        for n in events:
            require(n <= len(prefix) and prefix[n-1]>3, 'restricted endpoint')
            routes = set(selected(n))
            for k in selected(n):
                if prefix[k-1] >= threshold:
                    routes.update(selected(k))
            resources.update(j for j in routes if j>=2 and prefix[j-1]<3)
        dd = sum(prefix[n-1]-3 for n in events)
        cc = capacity(prefix,resources)
        exact(record['resources'],sorted(resources),'restricted union')
        exact(record['demand'],dd,'restricted demand')
        exact(record['capacity'],cc,'restricted capacity')
        require(dd>cc,'restricted shortage absent')
        restricted_results.append({'relay_min':threshold,'demand':dd,'capacity':cc})
    # No historical full leastness beyond197 is claimed by this function.
    return {'forest196_edges':494,'dense197_vertices':11,'dense197_edges':31,
            'branch_length':101,'branch_nonleast_endpoint':62,
            'fresh_full_leastness_horizon':197,'restricted_selected_geometry':restricted_results,
            'restricted_full_historical_leastness':'not checked',
            'restricted_geometry_comparison_policy':'all sources; stop only at genuine blocker'}


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--certificate',type=Path,default=PRIVATE_FILE)
    parser.add_argument('--extras',action='store_true')
    parser.add_argument('--data',type=Path,default=DATA_FILE)
    args = parser.parse_args(argv)
    certificate = load_json(args.certificate)
    report = {'private':check_private_certificate(certificate),
              'small_geometry':check_small_geometry(certificate['prefix'])}
    if args.extras:
        report['extras'] = check_extra_certificates(load_json(args.data))
    print(json.dumps(report,sort_keys=True))
    return 0


if __name__ == '__main__':
    try:
        raise SystemExit(main())
    except (CertificateError, OSError, json.JSONDecodeError) as error:
        raise SystemExit(f'INVALID: {error}')
