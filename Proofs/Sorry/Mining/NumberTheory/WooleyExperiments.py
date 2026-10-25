#!/opt/sage-10.9/bin/python
"""Bounded checks of the literal Wooley-v1 arithmetic, not universal proofs.
No giant tower is materialized: modular exponentiation is exact. For every
reported least prime divisor every smaller prime is checked, not just one factor.
"""
import json
import math
import sys
import time
from sage.all import ZZ, prime_range, proof
from sage.env import SAGE_VERSION

start = time.perf_counter()
proof.all(True)
print('interpreter', sys.executable, 'Sage', SAGE_VERSION)
print('proof_settings', proof.all())
print('minimal_import', ZZ(7).is_prime(proof=True))

def primes_to(B):
    ps = [int(p) for p in prime_range(2, B + 1)]
    assert all(ZZ(p).is_prime(proof=True) for p in ps)
    # Independent exhaustive trial division checks list completeness on our tiny bounds.
    trial = [p for p in range(2, B + 1)
             if all(p % d for d in range(2, math.isqrt(p) + 1))]
    assert ps == trial
    return ps

def least_from_residues(n, exponent, bound):
    for p in primes_to(bound):
        if (pow(n, exponent, p) - 1) % p == 0:
            return p
    raise AssertionError(('no prime divisor before bound', n, bound))

lemma_rows = []
for n in range(2, 201):
    ps = primes_to(n + 1)
    absent = next(p for p in ps if n % p)
    exponent = n ** n
    actual = least_from_residues(n, exponent, absent)
    assert actual == absent
    # The source proof's nontrivial side clause, including prime-power multiplicities.
    assert exponent % (absent - 1) == 0
    m = (n - 1).bit_length()  # exact ceil(log_2 n) for n>=2
    assert 2 ** (m - 1) < n <= 2 ** m
    assert least_from_residues(n, n ** m, absent) == absent
    if n <= 12:
        lemma_rows.append({'n': n, 'least_absent': absent, 'ceil_log2': m})
print('lemma_and_reduced_exponent', json.dumps({'n_inclusive': [2,200], 'sample':lemma_rows}))

orbit = [2]
n = 2
interval_rows = []
# Source first-four-prime products: n=2,6,30,210; full exponents <=210^210.
for k in range(1, 5):
    q = next(p for p in primes_to(31) if p > orbit[-1])
    actual = least_from_residues(n, n ** n, q)
    m = (n - 1).bit_length()
    assert actual == q == least_from_residues(n, n ** m, q)
    interval = [p for p in primes_to(2*q-1) if q <= p]
    residues = [(p, (pow(n,n**n,p)-1)%p) for p in interval]
    assert all(r == 0 for p,r in residues)
    interval_rows.append({'k':k,'prefix_product':n,'next_prime':q,'interval_residues':residues})
    orbit.append(actual)
    n *= actual
print('actual_orbit_prefix', orbit)
print('interval_claim', json.dumps(interval_rows))

factorial_rows = []
for N in range(0, 31):
    f = math.factorial(N)
    q = next(p for p in primes_to(41) if p > N)
    r = least_from_residues(f, f, q)
    assert r == q
    if N <= 10:
        # Even triple factorial tower checked without forming the outer power.
        assert least_from_residues(f, f ** f, q) == q
        factorial_rows.append({'N':N,'factorial':f,'least_divisor':q,
                               'value_zero':N <= 1})
print('factorial_double_N_0_30_triple_N_0_10', json.dumps(factorial_rows))
print('scope: exact finite checks only; no universal proof, no full factorization, no OEIS selected')
print('runtime_seconds', time.perf_counter()-start)
