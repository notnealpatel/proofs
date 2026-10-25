"""Exact, bounded checks for arXiv:1508.03039v2; never a universal proof.
Run: /opt/sage-10.9/bin/python Programs/NumberTheory/EuclidMullinGraphExperiments.py
"""
from itertools import permutations
from math import gcd, prod
from pathlib import Path
import re
import sys
from time import perf_counter
from sage.all import ZZ, factor, proof
from sage.version import version

started = perf_counter()
proof.all(True)
print('Python', sys.executable)
print('Sage', version, 'import sage.all: OK; proof.all=True')


def factors(n):
    fac = factor(ZZ(n), proof=True)
    assert prod(int(p) ** int(e) for p, e in fac) == n
    assert all(p.is_prime(proof=True) for p, _ in fac)
    return [int(p) for p, _ in fac]


def legal_path(n, labels):
    for p in labels:
        if not ZZ(p).is_prime(proof=True) or (n + 1) % p:
            return False
        n *= p
    return True


levels = [{1}]
expected = [1, 1, 1, 1, 1, 2, 4, 9, 24]
for k in range(8):
    levels.append({n * p for n in levels[-1] for p in factors(n + 1)})
assert [len(level) for level in levels] == expected
print('Exact distinct-node level counts 0..8:', expected)

for n, P, Q in [(19, (2, 3, 5), (5, 3, 2)), (29, (3, 2, 5), (5, 2, 3))]:
    assert legal_path(n, P) and legal_path(n, Q)
    assert prod(P) == prod(Q) == 30
    assert all(prod(P[:i]) != prod(Q[:i]) for i in range(1, 3))
print('Two source small multiple-triple roots verified: 19 and 29')

# Read the literal Lean transcription instead of maintaining another table copy.
text = (Path(__file__).resolve().parents[2] / 'Proofs/Sorry/NumberTheory/EuclidMullinGraphClaims.lean').read_text()
table_text = text.split('def tableProgressions :', 1)[1].split('/--', 1)[0]
rows = [(int(m), [int(a) for a in re.findall(r'\d+', entries)])
        for m, entries in re.findall(r'\((\d+), \[([^\]]*)\]\)', table_text)]
assert len(rows) == 18 and sum(len(a) for _, a in rows) == 42
checked = 0
for m, residues in rows:
    primes = factors(m)
    assert prod(primes) == m  # squarefree, without multiplicities
    assert len(set(residues)) == len(residues)
    for a in residues:
        assert 0 < a < m and gcd(a, m) == 1
        paths = [P for P in permutations(primes) if legal_path(a, P)]
        witnesses = [(P, Q) for P in paths for Q in paths
                     if P != Q and all(prod(P[:i]) != prod(Q[:i])
                                       for i in range(1, len(P)))]
        assert witnesses, (m, a)
        P, Q = witnesses[0]
        print('AP witness:', 'modulus', m, 'root', a, 'paths', P, Q,
              'endpoint', a * m)
        checked += 1
print('All', checked, 'Table 2.3 progressions have exact irreducible path witnesses')
print('This does NOT prove a witness root is reachable from 1, nor infinite recurrence.')

# Check the actual rightmost-node definition on an explicitly bounded prefix.
node = 1
labels = []
for _ in range(6):
    p = max(factors(node + 1))
    labels.append(p)
    node *= p
assert labels == [2, 3, 7, 43, 139, 50207]
print('Rightmost branch first six edge primes:', labels)
print('All bounded checks passed; no infinitude/asymptotic assertion decided.')
print('Elapsed seconds:', f'{perf_counter() - started:.6f}')
