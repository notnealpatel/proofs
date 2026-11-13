#!/usr/bin/env python3
"""Exact bounded canonical obstruction to a proposed A400000 latency estimate.

Zero-based root x[0]=0; source i<n is visible at trial h iff EVERY original
intermediate i<k<n satisfies
    (n-i)*x[k] <= (n-k)*x[i] + (k-i)*h.
Weak ties count. The canonical choice has F_n(x[n])=x[n] and F_n(h)>h for
EVERY nonnegative integer h<x[n], not merely selected equality.

This checker reads the existing 4045-term fixture and uses only its first
3984 terms. It generates no sequence. It validates all historical trials in
that prefix, then independently checks every original intermediate at the two
decisive endpoints. No search, threshold tuning, or larger-case regeneration.
The refuted proposal QS16 is: for every integer B>=2 and consecutive B-high
indices i<j with 4*(j-i)>B, 16*(j-i)>=(B-1)**2. The fixed canonical witness is
B=148,i=2720,j=3983. A finite failure refutes this literal universal proposal,
NOT a quadratic estimate with another constant, an eventual-in-B law, or the
original asymptotic objective limsup P_N/N<=3.

Run: python3 Programs/Combinatorics/A400000SparseLatency.py
Python arbitrary-precision integer verification, not a Lean/kernel certificate.
Import is inert; execution prints a JSON report and writes no files.
"""
import hashlib
import json
from pathlib import Path


class ValidationError(ValueError):
    """A mathematical or fixture check failed."""


def require(condition, message):
    if not condition:
        raise ValidationError(message)


def slope_fan(x, n, h):
    """Right-to-left minimum rational slope; equality retains every source."""
    result = []
    best = None
    for i in range(n - 1, -1, -1):
        numerator, denominator = h - x[i], n - i
        if best is None or numerator * best[1] <= best[0] * denominator:
            result.append(i)
            best = (numerator, denominator)
    return result[::-1]


def literal_fan(x, n, h):
    """Independent tiny-case direct geometry with all original intermediates."""
    return [i for i in range(n) if all(
        (n - i) * x[k] <= (n - k) * x[i] + (k - i) * h
        for k in range(i + 1, n))]


def check_history(x):
    require(bool(x) and x[0] == 0, "canonical root must be zero")
    require(all(type(v) is int and v >= 0 for v in x), "natural heights required")
    trials = comparisons = 0
    for n, selected in enumerate(x):
        for h in range(selected + 1):
            count = len(slope_fan(x, n, h))
            trials += 1
            comparisons += n
            require(count == h if h == selected else count > h,
                    f"historical leastness failed at {(n, h, count, selected)}")
    return trials, comparisons


def smoke_tests():
    require(slope_fan([0], 0, 0) == [], "empty fan")
    require(slope_fan([0], 1, 0) == [0], "adjacent root")
    require(slope_fan([0, 1, 1], 3, 1) == [1, 2], "weak tie")
    require(slope_fan([0, 1, 1], 3, 0) == [2], "original blocker")
    for word in ([0], [0, 0, 0, 0], [3, 2, 1, 0],
                 [0, 1, 1, 2], [0, 4, 1, 3, 2]):
        for n in range(len(word) + 1):
            for h in range(n + 1):
                require(slope_fan(word, n, h) == literal_fan(word, n, h),
                        f"slope/geometry disagreement: {(word, n, h)}")
    check_history([0])
    check_history([0, 1, 1])
    require(len(slope_fan([0, 1], 2, 2)) == 2, "selected equality example")
    try:
        check_history([0, 1, 2])
    except ValidationError:
        pass
    else:
        raise ValidationError("selected-but-nonleast history was accepted")


def endpoint_threshold_check(x, n):
    """Ceil thresholds from ALL (i,k), independent of the slope recursion."""
    thresholds = []
    inequalities = 0
    for i in range(n):
        threshold = 0
        for k in range(i + 1, n):
            numerator = (n - i) * x[k] - (n - k) * x[i]
            denominator = k - i  # strictly positive
            ceiling = -((-numerator) // denominator)
            threshold = max(threshold, ceiling)
            inequalities += 1
        thresholds.append(threshold)
    counts = []
    for h in range(x[n] + 1):
        fan = [i for i, threshold in enumerate(thresholds) if threshold <= h]
        require(fan == slope_fan(x, n, h), f"endpoint fan disagreement at {(n, h)}")
        counts.append(len(fan))
    require(counts[-1] == x[n], f"endpoint equality failed at {n}")
    require(all(count > h for h, count in enumerate(counts[:-1])),
            f"endpoint lower-trial exclusion failed at {n}")
    return {"n": n, "height": x[n], "original_intermediate_inequalities": inequalities,
            "all_trial_counts": counts}


def main():
    smoke_tests()
    path = Path(__file__).resolve().with_name("A400000EvidenceData.json")
    raw = path.read_bytes()
    fixture = json.loads(raw)["canonical_prefix_4045"]
    require(len(fixture) == 4045, "expected existing 4045-term fixture")
    x = fixture[:3984]
    trials, comparisons = check_history(x)
    checks = [endpoint_threshold_check(x, n) for n in (2720, 3983)]
    B, i, j = 148, 2720, 3983
    require((x[i], x[j]) == (148, 165), "unexpected witness heights")
    require(x[i] >= B and x[j] >= B and all(x[k] < B for k in range(i + 1, j)),
            "witness must be consecutive B-high endpoints")
    d = j - i
    require(4 * d > B, "witness must be sparse")
    require(16 * d < (B - 1) ** 2, "QS16 must fail strictly")
    print(json.dumps({
        "N_used": len(x), "root": x[0], "primitive_smoke_tests": "passed",
        "full_historical_all_trial_checks": trials,
        "slope_source_comparisons": comparisons,
        "independent_endpoint_checks": checks,
        "witness": {"B": B, "i": i, "j": j, "d": d, "xi": x[i], "xj": x[j],
                    "lhs": 16 * d, "rhs": (B - 1) ** 2},
        "fixture_sha256": hashlib.sha256(raw).hexdigest(),
        "scope": "QS16 refuted; no asymptotic disproof or Lean certification"
    }, indent=2))


if __name__ == "__main__":
    main()
