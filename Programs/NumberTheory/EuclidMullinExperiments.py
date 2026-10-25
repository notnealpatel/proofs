#!/opt/sage-10.9/bin/python
"""Bounded exact experiments for OEIS A000945 and A167604.

Run with:
    /opt/sage-10.9/bin/python Programs/NumberTheory/EuclidMullinExperiments.py

The bounds are intentionally fixed: 8 terms of A000945 and 16 terms of
A167604.  All integer factorization and primality calls request proof=True.
"""

import sys
import time
import sage.all as sage_all
from sage.all import ZZ, divisors, factor, kronecker_symbol, next_prime
from sage.version import version as sage_version

A000945_BOUND = 8
A167604_BOUND = 16
RESIDUE_PRIME_BOUND = 1000
A000945_OEIS_PREFIX = [2, 3, 7, 43, 13, 53, 5, 6221671]
A167604_OEIS_PREFIX = [2, 3, 5, 11, 37, 13, 7, 29,
                       17, 19, 43, 23, 47, 41, 53, 31]


def certified_prime(n):
    """Provable integer primality, explicitly overriding any global flag."""
    return ZZ(n).is_prime(proof=True)


def certified_factor(n):
    """Certified factorization plus independent reconstruction checks."""
    n = ZZ(n)
    fac = factor(n, proof=True)
    assert fac.value() == n
    assert all(certified_prime(p) for p, _ in fac)
    return fac


def least_prime_factor(n):
    fac = certified_factor(n)
    assert len(fac) > 0
    return ZZ(fac[0][0]), fac


def a000945_terms(bound):
    terms = []
    N = ZZ(1)
    rows = []
    for index in range(1, bound + 1):
        candidate = N + 1
        p, fac = least_prime_factor(candidate)
        assert all(candidate % q != 0 for q in prime_list_below(p))
        terms.append(p)
        rows.append((index, N, candidate, p, str(fac)))
        N *= p
    return terms, rows


def prime_list_below(limit):
    """Certified list of positive primes below limit."""
    result = []
    p = ZZ(2)
    while p < limit:
        assert certified_prime(p)
        result.append(p)
        p = next_prime(p, proof=True)
    return result


def least_kronecker_prime(N):
    """Least prime p with Kronecker symbol (-N|p)=1, with scan trace."""
    p = ZZ(2)
    trace = []
    while True:
        assert certified_prime(p)
        symbol = ZZ(kronecker_symbol(-N, p))
        trace.append((p, symbol))
        if symbol == 1:
            assert all(symbol0 != 1 for _, symbol0 in trace[:-1])
            return p, trace
        p = next_prime(p, proof=True)


def a167604_terms(bound):
    terms = []
    N = ZZ(1)
    rows = []
    kronecker_rows = []

    for index in range(1, bound + 1):
        # N is the product of the already generated terms.  Because these
        # primes are distinct, its divisors are exactly the subset products.
        assert len(set(terms)) == len(terms)
        assert all(certified_prime(p) for p in terms)
        assert all(e == 1 for _, e in certified_factor(N))
        all_ds = divisors(N)
        assert len(all_ds) == 2 ** len(terms)

        # Complementary subsets give the same sum, so retain one d <= N/d.
        representatives = [d for d in all_ds if d <= N // d]
        assert len(representatives) == (1 if N == 1 else 2 ** (len(terms) - 1))
        data = []
        for d in representatives:
            subset_sum = ZZ(d + N // d)
            p, fac = least_prime_factor(subset_sum)
            data.append((p, ZZ(d), subset_sum, fac))
        p, witness_d, witness_sum, witness_fac = min(
            data, key=lambda item: (item[0], item[1]))

        # Check the equivalent OEIS Maple formulation: p is the least prime
        # factor of Product_{d|N}(d + N/d).  We do not materialize that very
        # large product.  Exact modular products show p divides it and every
        # smaller certified prime does not; the first fact is also witnessed
        # by the selected factor above.
        def product_mod(q):
            residue = ZZ(1)
            for d in all_ds:
                residue = (residue * ((d + N // d) % q)) % q
            return residue

        assert product_mod(p) == 0
        smaller_primes = prime_list_below(p)
        assert all(product_mod(q) != 0 for q in smaller_primes)
        assert witness_sum % p == 0

        kprime, scan = least_kronecker_prime(N)
        kronecker_rows.append((index, N, p, kprime, p == kprime, scan))
        rows.append((index, N, len(all_ds), len(representatives), p,
                     witness_d, witness_sum, str(witness_fac),
                     len(smaller_primes)))
        terms.append(p)
        N *= p

    assert len(set(terms)) == len(terms)
    assert all(certified_prime(p) for p in terms)
    assert all(e == 1 for _, e in certified_factor(N))
    return terms, rows, kronecker_rows


def squarefree_residue_sets(bound):
    """Exact subset-product residues for all primes q <= bound (Booker C5).

    Each update either omits or includes the next smaller prime exactly once.
    This computes the residues of positive divisors of the primorial without
    materializing its exponentially many divisors. No floating point is used.
    """
    primes = prime_list_below(ZZ(bound) + 1)
    failures = []
    for index, q in enumerate(primes):
        residues = {ZZ(1) % q}
        for p in primes[:index]:
            residues |= {(r * p) % q for r in residues}
        assert ZZ(0) not in residues
        missing = sorted(set(range(1, int(q))) - residues)
        if missing:
            failures.append((int(q), list(map(int, missing))))
    return len(primes), failures


def main():
    started = time.perf_counter()
    sage_all.proof.arithmetic(True)
    print(f"sys.executable={sys.executable}")
    print(f"Sage version={sage_version}")
    print("import sage.all=OK")
    print(f"proof arithmetic={sage_all.proof.arithmetic()}")
    print(f"bounds: A000945={A000945_BOUND}, A167604={A167604_BOUND}")

    em_terms, em_rows = a000945_terms(A000945_BOUND)
    assert em_terms == list(map(ZZ, A000945_OEIS_PREFIX))
    print(f"A000945 terms={list(map(int, em_terms))}")
    for index, N, candidate, p, fac in em_rows:
        print(f"A000945 n={index}: previous_product={N}; N+1={candidate}; "
              f"factor={fac}; least={p}")
    print("A000945 source-prefix agreement=True")

    chua_terms, chua_rows, kronecker_rows = a167604_terms(A167604_BOUND)
    assert chua_terms == list(map(ZZ, A167604_OEIS_PREFIX))
    print(f"A167604 terms={list(map(int, chua_terms))}")
    for row in chua_rows:
        (index, N, divisor_count, partition_count, p, d, subset_sum,
         fac, smaller_count) = row
        print(f"A167604 n={index}: previous_product={N}; divisors={divisor_count}; "
              f"complementary_partitions={partition_count}; least={p}; "
              f"witness_d={d}; witness_sum={subset_sum}; factor={fac}; "
              f"product_LPF_certificate=True (smaller_primes={smaller_count})")
    print("A167604 source-prefix agreement=True; distinct certified primes=True; "
          "squarefree prefix products=True")

    failures = []
    for index, N, actual, predicted, agrees, scan in kronecker_rows:
        trace_text = ",".join(f"{p}:{s}" for p, s in scan)
        print(f"Kronecker n={index}: previous_product={N}; actual={actual}; "
              f"least_symbol_one_prime={predicted}; agrees={agrees}; "
              f"scan(p:symbol)=[{trace_text}]")
        if not agrees:
            failures.append((index, int(actual), int(predicted)))
    print(f"Kronecker conjecture failures through n={A167604_BOUND}: {failures}")
    print("Legendre-domain note: n=1 uses p=2 and Kronecker(-1,2)=1; "
          "the ordinary Legendre symbol is only defined for odd prime denominators.")
    count, exceptions = squarefree_residue_sets(RESIDUE_PRIME_BOUND)
    assert exceptions == [(5, [4]), (7, [4])]
    print(f"Booker S_q: all {count} primes q<= {RESIDUE_PRIME_BOUND}; "
          f"missing nonzero residues={exceptions}")
    print("Booker S_q conjecture: bounded agreement outside exceptions 5,7; not a proof")
    print(f"elapsed_seconds={time.perf_counter() - started:.6f}")


if __name__ == "__main__":
    main()
