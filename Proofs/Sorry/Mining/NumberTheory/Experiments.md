# Exact bounded experiments: A000945 and A167604

## Scope and provenance

This directory contains a reproducible **bounded experiment**, not a proof of
any universal sequence claim.

The definitions and displayed prefixes were taken from the two fetched OEIS
primary records supplied for this task:

- `/tmp/yah/dl/01a17150-ed55-71aa-ab8a-e84987b5d2e7/fetch-1792902719140-2349642.txt`
  (A000945), and
- `/tmp/yah/dl/01a17150-ed55-71aa-ab8a-e84987b5d2e7/fetch-1792902718158-5ce7692.txt`
  (A167604).

The records use one-based indexing.  Their operative definitions are:

- **A000945:** `a(1)=2`; `a(n+1)` is the smallest prime factor of
  `1 + product(a(k), k=1..n)`.  Equivalently, starting with the empty product
  `N=1`, repeatedly append the least prime factor of `N+1`.
- **A167604:** `a(1)=2`; the next term is the minimum, over a subset `I` of
  the preceding indices, of the least prime factor of
  `product(I) + product(I')`, where `I'` is the complementary subset.  The
  record notes that the empty-prefix rule already produces 2, so the program
  uses that uniform rule at index 1.

The A167604 `%F` field separately proposes that `a(n)` equals the least prime
`p` for which `Kronecker(-N,p)=1`, where `N` is the preceding product.  The
field calls this a Legendre symbol, but its supplied PARI code uses
`Kronecker`. The experiment tests this quadratic-character assertion independently of the sequence generator. The full Booker paper also reports Alekseyev's conjecture (Introduction ¶5); the Kronecker convention at denominator 2 comes from the OEIS program, not an explicit convention in Booker. Neither finite sequence agreement nor this character test proves the every-prime question.

## Environment and documentation probes

The wrapper invocation `sage -python` had already failed as unsupported in
this environment, so it was not used.  The Sage interpreter was invoked
directly.  The successful identity probe reported:

```text
sys.executable=/opt/sage-10.9/bin/python
Sage version=10.9
import sage.all=OK
proof arithmetic=True
factor(1807, proof=True)=13 * 139
is_prime(43)=True
kronecker_symbol(-1,2)=1
elapsed_seconds=0.629311
```

An initial probe tried `from sage.all import SAGE_VERSION` and failed with
`ImportError`; a focused correction used `sage.version.version`.  This was an
API-probe error, not a mathematical or Sage-availability failure.

`sagedoc` was installed at `/home/exedev/bin/sagedoc`.  Although the inherited
`SAGEDOC_PYTHON` was empty, all documentation lookups explicitly selected the
intended environment:

```sh
SAGEDOC_PYTHON=/opt/sage-10.9/bin/python sagedoc factor
SAGEDOC_PYTHON=/opt/sage-10.9/bin/python sagedoc is_prime
SAGEDOC_PYTHON=/opt/sage-10.9/bin/python sagedoc kronecker_symbol
SAGEDOC_PYTHON=/opt/sage-10.9/bin/python sagedoc divisors
SAGEDOC_PYTHON=/opt/sage-10.9/bin/python sagedoc next_prime
```

The exact-hit documentation confirms `factor(n, proof=None, ...)`, that
integer `is_prime` follows the arithmetic proof flag, the integer-domain
Kronecker signature, sorted positive integer divisors, and
`next_prime(n, proof=None)`.  A direct focused method probe additionally
reported `ZZ(2).is_prime` signature `(proof=None)` and accepted
`proof=True`.

## Reproduction

From the repository root:

```sh
/opt/sage-10.9/bin/python Proofs/Sorry/Mining/NumberTheory/Experiments.py
```

The script fixes the bounds at 8 and 16, sets Sage's arithmetic proof flag,
and also passes `proof=True` explicitly to every factorization, primality
method, and next-prime call.  Every factorization is reconstructed and every
reported factor is subjected to certified primality testing.

## Definition validation

For an A167604 prefix product `N`, the already-generated terms are checked to
be distinct certified primes and `factor(N, proof=True)` is checked to have
only exponent 1.  Thus the `2^r` positive divisors of `N` are in bijection
with the subsets of its `r` prime factors.  A divisor `d` represents one
subset product, and `N/d` its complementary product.  The script checks the
expected divisor count and evaluates `d + N/d`.  Because `d` and `N/d` give
the same sum, only the representative with `d <= N/d` is factored.

The OEIS Maple formulation says equivalently to take the least prime factor
of

```text
Product_{d | N} (d + N/d).
```

The script does not materialize this increasingly large product.  For the
selected certified prime `p`, it computes the full product modulo `p` over
**all** divisors and obtains zero.  For every certified prime `q < p`, it
computes the same exact modular product and obtains a nonzero residue.  This
certifies that `p` is the product's least prime factor and independently
checks the equivalence at every generated prefix.

## Observed output

Run identity, bounds, and timing:

```text
sys.executable=/opt/sage-10.9/bin/python
Sage version=10.9
import sage.all=OK
proof arithmetic=True
bounds: A000945=8, A167604=16
elapsed_seconds=1.296687
```

### A000945: exact first 8 terms

```text
[2, 3, 7, 43, 13, 53, 5, 6221671]
```

The certified `N+1` factorizations were:

| n | preceding N | factorization of N+1 | least |
|---:|---:|:---|---:|
| 1 | 1 | 2 | 2 |
| 2 | 2 | 3 | 3 |
| 3 | 6 | 7 | 7 |
| 4 | 42 | 43 | 43 |
| 5 | 1806 | 13 * 139 | 13 |
| 6 | 23478 | 53 * 443 | 53 |
| 7 | 1244334 | 5 * 248867 | 5 |
| 8 | 6221670 | 6221671 | 6221671 |

This agrees exactly with the first eight values in the fetched A000945
record, including `6221671` (the record itself warns about a historical typo
`6221271`).

### A167604: exact first 16 terms

```text
[2, 3, 5, 11, 37, 13, 7, 29, 17, 19, 43, 23, 47, 41, 53, 31]
```

Here `parts` is the number of complementary-pair representatives actually
factored.  Each displayed `d` is a subset product witnessing the selected
least prime.

| n | preceding N | divisors | parts | a(n) | witness d | d+N/d and certified factorization |
|---:|---:|---:|---:|---:|---:|:---|
| 1 | 1 | 1 | 1 | 2 | 1 | 2 = 2 |
| 2 | 2 | 2 | 1 | 3 | 1 | 3 = 3 |
| 3 | 6 | 4 | 2 | 5 | 2 | 5 = 5 |
| 4 | 30 | 8 | 4 | 11 | 5 | 11 = 11 |
| 5 | 330 | 16 | 8 | 37 | 15 | 37 = 37 |
| 6 | 12210 | 32 | 16 | 13 | 6 | 2041 = 13 * 157 |
| 7 | 158730 | 64 | 32 | 7 | 3 | 52913 = 7 * 7559 |
| 8 | 1111110 | 128 | 64 | 29 | 5 | 222227 = 29 * 79 * 97 |
| 9 | 32222190 | 256 | 128 | 17 | 1 | 32222191 = 17 * 587 * 3229 |
| 10 | 547777230 | 512 | 256 | 19 | 3 | 182592413 = 19 * 157 * 61211 |
| 11 | 10407767370 | 1024 | 512 | 43 | 39 | 266865869 = 43 * 1447 * 4289 |
| 12 | 447533996910 | 2048 | 1024 | 23 | 10 | 44753399701 = 23 * 5903 * 329629 |
| 13 | 10293281928930 | 4096 | 2048 | 47 | 10 | 1029328192903 = 47 * 103 * 5669 * 37507 |
| 14 | 483784250659710 | 8192 | 4096 | 41 | 91 | 5316310446901 = 41 * 3623 * 35789707 |
| 15 | 19835154277048110 | 16384 | 8192 | 53 | 10 | 1983515427704821 = 53 * 59 * 634318972723 |
| 16 | 1051263176683549830 | 32768 | 16384 | 31 | 5 | 210252635336709971 = 31 * 1445503 * 4692029747 |

All 16 values agree exactly with the fetched A167604 prefix.  At every row,
the full-product modular least-factor certificate passed.  The resulting 16
terms are distinct certified primes, and every generated prefix product is
squarefree.

### Counterexample-first check of the OEIS `%F` conjecture

Scanning certified primes from 2 upward gave these least primes with
`Kronecker(-N,p)=1`:

```text
[2, 3, 5, 11, 37, 13, 7, 29, 17, 19, 43, 23, 47, 41, 53, 31]
```

They equal the independently generated A167604 terms at all 16 tested
indices.  The exact run reported:

```text
Kronecker conjecture failures through n=16: []
```

This is **bounded agreement only**, not evidence sufficient for a universal
proof.  In particular, no counterexample was found within the requested
prefix; the program does not silently strengthen or repair the conjecture.

There is a real domain issue in the record's wording at the boundary.  At
`n=1`, `N=1`, and the winning value is `p=2` because
`Kronecker(-1,2)=1`.  The ordinary Legendre symbol `(a/p)` is defined for an
odd prime denominator, so describing this first case as a Legendre-symbol
calculation is not literally valid without a separate convention.  Using
the Kronecker symbol, as the record's PARI code does, resolves the boundary
case explicitly.

## Integrated extension: Booker's `S_q` conjecture

After integrating the sequence experiment, the parent added
`squarefree_residue_sets` to the same reproducible script and reran it in
the intended Sage interpreter. It tests **every prime `q ≤ 1000`** (168 primes),
including `q=2,3,5,7`, by starting with residue set `{1 mod q}` and replacing
`R` by `R ∪ {p*r mod q : r ∈ R}` for each prime `p<q`. The update uses the old
set on its right-hand side. Thus each smaller prime is used at most once and
the resulting set is exactly the residues of positive divisors of
`∏_{p<q}p`, without enumerating exponentially many divisors. This is a
finite exact-arithmetic invariant, not a heuristic sampling scheme.

Integrated command (executed through `tool_task`, timeout 180 seconds):

```sh
/opt/sage-10.9/bin/python Proofs/Sorry/Mining/NumberTheory/Experiments.py > /tmp/nt-round1-experiments.log 2>&1
```

Exit 0. Identity output: `/opt/sage-10.9/bin/python`, Sage 10.9,
`import sage.all=OK`, arithmetic proof flag `True`. Final output:

```text
Kronecker conjecture failures through n=16: []
Booker S_q: all 168 primes q<= 1000; missing nonzero residues=[(5, [4]), (7, [4])]
Booker S_q conjecture: bounded agreement outside exceptions 5,7; not a proof
elapsed_seconds=2.593831
```

In particular the two source exclusions are genuinely needed in this bound:
`S_5={1,2,3}` and `S_7={1,2,3,5,6}`. No other failure was found through 1000.
The run also reran all first-8/first-16 sequence and character checks above;
these outcomes are **not** universal coverage proofs or refutations.
