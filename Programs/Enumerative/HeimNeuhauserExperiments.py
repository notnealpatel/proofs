"""Exact partition-inequality experiments: Run with Sage Python.

Source table/data checks are executed from the source reader's independent
script first. This extension compares the actual encoded BO rows, full stated
experimental window, and an independently coded divisor recurrence. No finite
check proves a universal tail, least cutoff, or conjecture.
"""
from pathlib import Path
import re
import runpy
import sys
import time
from sage.all import ZZ, divisors
from sage.version import version

ROOT = Path(__file__).resolve().parent
start = time.perf_counter()
source = runpy.run_path(str(ROOT / 'HeimNeuhauserSourceExperiments.py'))
count_dp = source['count_dp']
print('extension_interpreter=' + sys.executable)
print('extension_Sage=' + version)
N = 1001  # supplies neighbor n+1 at the last tested center1000
ordinary = count_dp(0, N)
counts = {k: count_dp(k, N) for k in range(2, 101)}
assert all(x > 0 for x in ordinary)
assert all(x > 0 for row in counts.values() for x in row)
assert ordinary[25]**2 - ordinary[24]*ordinary[26] == -2936
print('ordinary_n25_signed_difference=-2936')
assert [n for n in range(1, 1001) if ordinary[n]**2 < ordinary[n-1]*ordinary[n+1]] == list(range(1, 26, 2))

# Different exact implementation of the source divisor recurrence, not a
# second wrapper around the allowed-parts DP or Sage partition enumerator.
def recurrence(k, M):
    g = [ZZ(0)] * (M+1)
    for m in range(1, M+1):
        g[m] = sum(divisors(m)) - (k*sum(divisors(m//k)) if k and m % k == 0 else 0)
    c = [ZZ(1)]
    for n in range(1, M+1):
        total = sum(g[j]*c[n-j] for j in range(1, n+1))
        assert total % n == 0
        c.append(total//n)
    return c
for k in (0, 2, 3, 4, 10, 29, 30, 100):
    assert recurrence(k, 150) == (ordinary if k == 0 else counts[k])[:151]
print('independent_recurrence_vs_allowed_parts_DP=k0,2,3,4,10,29,30,100;n0..150;PASS')

code = (ROOT.parents[1] / 'Proofs/Sorry/Enumerative/HeimNeuhauserClaims.lean').read_text()
def finite_pairs(name):
    block = code.split('def ' + name, 1)[1].split('/--', 1)[0]
    return set((int(a), int(b)) for a,b in re.findall(r'\((\d+), (\d+)\)', block))
def rows(name):
    block = code.split('def ' + name, 1)[1].split('/--', 1)[0]
    result = {}
    for k, row in re.findall(r'(?s)\| (\d+) => (.*?)(?=\n  \|)', block):
        result[int(k)] = set((int(a), int(b)) for a,b in re.findall(r'\((\d+), (\d+)\)', row))
        if 'OrdinaryFailureRow a b' in row:
            result[int(k)] = finite_pairs('OrdinaryFailureRow')
    assert set(result) == set(range(2, 10))
    return result
Einf, Finf = finite_pairs('OrdinaryEqualityRow'), finite_pairs('OrdinaryFailureRow')
E, F = rows('RegularEqualityRow'), rows('RegularFailureRow')
checked = 0
for k in range(2, 101):
    c = counts[k]
    for a in range(2, 41):
        for b in range(a, 81):
            eq = (a,b) in (E[k] if k < 10 else Einf)
            fail = (a,b) in (F[k] if k < 10 else Finf) or (k == 2 and a == 2)
            delta = c[a]*c[b] - c[a+b]  # Sage signed integer, not Nat subtraction
            assert (delta == 0) == eq, (k,a,b,'equality',delta)
            assert (delta < 0) == fail, (k,a,b,'failure',delta)
            assert (delta > 0) == (not eq and not fail), (k,a,b,'residual',delta)
            checked += 1
for b in range(2, 501):
    assert counts[2][2]*counts[2][b] < counts[2][2+b]
for a in range(2, 41):
    for b in range(a, 81):
        delta = ordinary[a]*ordinary[b] - ordinary[a+b]
        assert (delta == 0) == ((a,b) in Einf)
        assert (delta < 0) == ((a,b) in Finf)
print('table1_mismatches=none')
print('table1_regular_sorted_pairs_checked=' + str(checked))
print('table1_domain=k2..100;a2..40;b=a..80;plus_k2_a2_b2..500')

last = {}
for k, c in counts.items():
    failures = [n for n in range(1, 1001) if c[n]**2 < c[n-1]*c[n+1]]
    last[k] = max(failures, default=0) + 1  # finite-observed candidate ONLY
    if k >= 30:
        assert failures == list(range(1, 26, 2)), (k, failures)
        assert c[25]**2 - c[24]*c[26] == -2936
assert [n for n in range(1,1001) if counts[3][n]**2 < counts[3][n-1]*counts[3][n+1]] == list(range(1,58,2))
print('stability_counterexamples_k30..100_n26..1000=none')
print('all_k30..100_finite_exceptions=positive_odd_1..25;failure_at25_checked')
print('finite_last_failure_plus1_k2..35=' + repr({k:last[k] for k in range(2,36)}))
assert all(last[k] == 26 for k in range(36,101))
print('finite_last_failure_plus1_k36..100=26;NOT_universal_minima')

# Fresh OEIS seed: finite signed box and independently enumerated unordered
# positive triples. Avoid cubic unused-w/c loops by solving the equality.
def signed_triples(n):
    return sum(-n <= 1-2*x-3*y <= n for x in range(-n,n+1) for y in range(-n,n+1))
def three_partitions(total):
    return sum(b <= total-a-b for a in range(1,total//3+1)
               for b in range(a,(total-a)//2+1))
seq = [signed_triples(n) for n in range(101)]
assert seq[:10] == [0,3,8,16,27,40,56,75,96,120]
assert all(seq[n] == three_partitions(4*n+2) for n in range(101))
assert all(seq[n] == (2*n+1)**2//3 for n in range(101))
assert (2*1-1)**2//3 == 0 != seq[1]
print('OEIS_A211480_distinct_enumerations=n0..100;PASS;stale_minus_formula_refuted_at1')
print('elapsed_seconds=' + format(time.perf_counter()-start, '.6f'))
print('Finite evidence only; no universal theorem or globally least cutoff is proved.')
print('status=PASS')
