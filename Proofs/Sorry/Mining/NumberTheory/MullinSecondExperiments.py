"""Exact bounded convention/certificate tests, not universal proofs."""
import sys
import time
from itertools import product
from sage.all import ZZ, factor, is_prime, kronecker_symbol, prime_range, proof
from sage.version import version

start = time.perf_counter()
proof.all(True)
print('interpreter:', sys.executable)
print('sage:', version)
print('proof settings:', proof.all())
N = ZZ(1)
terms = []
for k in range(6):
    fac = list(factor(N + 1, proof=True))
    assert all(p.is_prime(proof=True) for p, _ in fac)
    reconstructed = ZZ(1)
    for p, e in fac:
        reconstructed *= p ** e
    assert reconstructed == N + 1
    p = max(p for p, _ in fac)
    assert (N + 1) % p == 0
    # Complete certified factorization certifies absence of larger prime divisors.
    terms.append(p)
    N *= p
print('largest-factor labels source P1..P6:', terms)
assert terms == [2, 3, 7, 43, 139, 50207]

def disc(p):
    assert p != 2
    return p if p % 4 == 1 else -p

for q in [5, 11, 13, 17, 19]:
    candidates = [p for p in prime_range(q + 1) if p not in terms]
    assert all(p % 2 == 1 for p in candidates)
    rows = [[kronecker_symbol(-4, p) for p in candidates]]
    rows += [[kronecker_symbol(disc(r), p) for p in candidates]
             for r in terms if r != 2]
    assert all(v in [-1, 1] for row in rows for v in row)
    solutions = []
    for bits in product([0, 1], repeat=len(candidates)):
        vals = []
        for row in rows:
            v = ZZ(1)
            for a, b in zip(row, bits):
                v *= a ** b
            vals.append(v)
        if vals == [-1] + [1] * (len(rows) - 1):
            solutions.append(bits)
    print('CV prefix=6 target=', q, 'candidates=', candidates,
          'rows=', rows, 'consistent parity assignments=', solutions,
          'exclusion certificate=', not solutions)

s = ZZ(2)
for k in range(7):
    fac = list(factor(s, proof=True))
    assert all(p.is_prime(proof=True) for p, _ in fac)
    print('Sylvester index=', k, 'value=', s, 'factorization=', fac,
          'squarefree=', all(e == 1 for _, e in fac))
    assert all(e == 1 for _, e in fac)
    s = 1 + s * (s - 1)
print('elapsed seconds:', time.perf_counter() - start)
