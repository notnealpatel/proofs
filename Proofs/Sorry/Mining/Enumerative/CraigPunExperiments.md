# Craig--Pun exact restricted-partition experiments

This report is a reproducible, exact, **bounded** audit of William Craig and
Anna Pun, *A Note on the Higher Order Turán Inequalities for k-Regular
Partitions*, DOI
[10.1007/s40993-020-00228-8](https://doi.org/10.1007/s40993-020-00228-8),
arXiv:1911.05264v4 (20 August 2021). The selected primary source was
`/tmp/yah/dl/01a17150-ed55-71aa-ab8a-e84987b5d2e7/arXiv-1911-05264/main.tex`.
The executable artifact is
[`CraigPunExperiments.py`](CraigPunExperiments.py).

## Source statement and indexing

The primary source defines, around lines 823--857,

\[
 J_{\alpha}^{d,n}(X)=\sum_{j=0}^{d}\binom dj\alpha(n+j)X^j
\]

and defines `p_k(n)` to count unordered partitions of `n` in which **no part
is divisible by `k`**, for integer `k >= 2`.  Its generating function is

\[
 \sum_{n\geq0}p_k(n)q^n
 =\prod_{m\geq1}\frac{1-q^{km}}{1-q^m}.
\]

The constant coefficient gives `p_k(0)=1`, the unique empty partition.
Repeated allowed parts are permitted; order is not counted.  The source also
notes the equinumerous, but nonidentical, class in which every part occurs at
most `k-1` times.  In particular, `p_2(n)` is both the odd-part count and the
distinct-part count, but those two sets of partition objects are not equal.

The paper proves that for each fixed `k >= 2` and `d >= 1`, the Jensen
polynomials are eventually hyperbolic.  Here *hyperbolic* is explicitly
“all roots real.” Remark 1.3 after Corollary 1.2 calls the following values
**conjectural minimal Jensen shifts** `N_k(d)`:

| degree `d` | `k=2` | `k=3` | `k=4` | `k=5` |
|---:|---:|---:|---:|---:|
| 2 | 32 | 57 | 16 | 41 |
| 3 | 120 | 184 | 63 | 136 |
| 4 | 266 | 390 | 137 | 294 |

The formula really uses the shift shown in this table.  A neighbor inequality
centered at `m` corresponds to shift `n=m-1`.  Thus the degree-2 row becomes
the log-concavity centers `(33,58,17,42)`, and the degree-3 row becomes the
cubic centers `(121,185,64,137)`.  This recovers exactly the Craig--Pun values
later reported by Dong and Ji in arXiv:2303.05243, lines 1174--1181.  Dong--Ji
state minimality for `k=3,4,5`, say a similar argument verifies it, and omit
the details.  Their `k=2` statement at lines 141--146 gives the tails from 33
and 121 but does not itself add the word “minimal.”

For exact integer counts `a(n)=p_k(n)`, the weak signed formulas tested here
are

\[
 L_a(n)=a(n)^2-a(n-1)a(n+1)\geq0
\]

and

\[
 H_a(n)=4\bigl(a(n)^2-a(n-1)a(n+1)\bigr)
          \bigl(a(n+1)^2-a(n)a(n+2)\bigr)
 -\bigl(a(n)a(n+1)-a(n-1)a(n+2)\bigr)^2\geq0.
\]

These are Dong--Ji's literal weak log-concavity and cubic higher-order Turán
inequalities.  A zero succeeds.  The script does not replace them with a
strict normalized ratio inequality.

### Source and convention cautions

* In the conjecture environment around line 860, the final cutoff is printed
  `N(d)` although the preceding text names `N_k(d)`.  The subsequent theorem,
  corollary, and table retain dependence on `k`; this looks like a dropped
  subscript, and the experiment uses the unambiguous table.
* Around line 839 the paper says the Hermite matrix is positive definite iff
  a polynomial is hyperbolic.  With the paper's definition allowing repeated
  real roots, positive definiteness is too strong: repetition makes the
  Hermite matrix singular.  The program therefore checks roots directly and
  records multiplicity separately.  Repeated real roots count as
  hyperbolic.
* The source TeX spells the first author's surname `Criag`; the publication
  and DOI metadata use Craig.  This is bibliographic, not mathematical.

## Sage and `sagedoc` identity

`sagedoc` was available as `/home/exedev/bin/sagedoc`.  It was not allowed to
guess an interpreter from `PATH`; the exact public lookups were run as

```console
SAGEDOC_PYTHON=/opt/sage-10.9/bin/python sagedoc Partitions
SAGEDOC_PYTHON=/opt/sage-10.9/bin/python sagedoc PolynomialRing
```

Both returned JSON in exact-lookup mode.  Their public qualified names were
`sage.combinat.partition.Partitions` and
`sage.rings.polynomial.polynomial_ring_constructor.PolynomialRing`.
`Partitions` documents `Partitions(n)` as the combinatorial class of integer
partitions of `n`; `PolynomialRing(base_ring, name)` documents the
univariate-ring constructor used for `ZZ[z]` and `QQ[X]`.

A focused probe through that same interpreter inspected
`Polynomial.number_of_real_roots`.  Its documentation says roots are counted
without multiplicity, and its exact implementation calls PARI `polsturm`.
For a polynomial `f` over `QQ`, the script computes
`r=f/gcd(f,f')`; it declares `f` hyperbolic exactly when the exact number of
real roots of `r` equals `degree(r)`.  It separately records
`degree(gcd(f,f'))>0`, so a repeated real root is accepted but visible.  The
probe `(X-1)^2*(X+2)` returned two distinct real roots, degree three, and a
nontrivial gcd, as expected.  No floating roots or numerical tolerance are
used.

The successful experiment recorded:

```text
sys.executable=/opt/sage-10.9/bin/python
SAGEDOC_PYTHON=/opt/sage-10.9/bin/python
python=3.14.7 | packaged by conda-forge | (main, Sep  2 2026, 21:08:32) [GCC 15.3.0]
sage=10.9
platform=Linux-6.12.113-x86_64-with-glibc2.39
```

## Counting implementation and validation

For every `k`, the main dynamic program starts with `p_k(0)=1`, processes
only positive part sizes not divisible by `k`, and updates totals in ascending
order.  Ascending order permits unlimited repetition of an allowed part.  It
computes coefficients through 604 because a degree-4 polynomial at shift 600
uses `p_k(604)`.

This was checked in three materially different ways:

1. Hand-written source-object lists for every `k=2,3,4,5` and `n=0,...,5`
   agreed object-for-object with Sage iteration and with the DP counts.  The
   count rows were

   | `k` | `p_k(0),...,p_k(5)` |
   |---:|:---|
   | 2 | `1,1,1,2,2,3` |
   | 3 | `1,1,2,2,4,5` |
   | 4 | `1,1,2,3,4,6` |
   | 5 | `1,1,2,3,5,6` |

2. For every `n=0,...,30`, the script iterated **all actual objects** in
   `Partitions(n)`, retained exactly those whose every part has nonzero
   residue modulo `k`, and counted them.  All 124 comparisons agreed with the
   DP.  This is an independent object enumeration, not another call to the
   recurrence.
3. In exact `ZZ[z]`, finite products sufficient through degree 30 were
   expanded both as
   `prod_{k does not divide r} (1+z^r+z^(2r)+...)` and as
   `prod_r (1+z^r+...+z^((k-1)r))`.  Both coefficient lists agreed with the
   DP for all four `k`.  This also checks the coefficient bridge to the
   paper's product ratio, while not conflating the two object classes.

The common coefficient outputs through 30 were:

```text
k=2: [1,1,1,2,2,3,4,5,6,8,10,12,15,18,22,27,32,38,46,54,64,76,89,104,122,142,165,192,222,256,296]
k=3: [1,1,2,2,4,5,7,9,13,16,22,27,36,44,57,70,89,108,135,163,202,243,297,355,431,513,617,731,874,1031,1225]
k=4: [1,1,2,3,4,6,9,12,16,22,29,38,50,64,82,105,132,166,208,258,320,395,484,592,722,876,1060,1280,1539,1846,2210]
k=5: [1,1,2,3,5,6,10,13,19,25,34,44,60,76,100,127,164,205,262,325,409,505,628,769,950,1156,1414,1713,2081,2505,3026]
```

The name `Partitions(n, regular=k)` was **not** assumed to encode the paper's
object class.  An actual probe at `n=k` showed, for example,
`Partitions(2,regular=2)=[(2)]`, whereas the source's no-even-part class is
`[(1,1)]`.  The counts are equinumerous, but the objects differ.  All main
checks use the literal part filter.

Finally, actual distinct-part and odd-part object counts agreed for each
`n=0,...,30`, giving the displayed `k=2` row.  This is only a bounded count
comparison.  It does not assert identity of the object sets, construct the
Euler/Glaisher bijection, or supply a Lean bridge.

## Exact Jensen scan: all twelve table cells

Every polynomial

\[
 J_{p_k}^{d,n}(X)=\sum_{j=0}^{d}\binom djp_k(n+j)X^j
\]

was built in `QQ[X]` for `k=2,...,5`, `d=2,3,4`, and every shift
`n=0,...,600`.  There were no degree drops.  The profile shown below is
`distinct real roots / radical degree`; the polynomial's full degree is `d`.
Every proposed cutoff passed through 600, and its immediately preceding
shift failed by having nonreal roots.  In fact, in this executed window the
last failure was always exactly `T-1`.

| `d` | `k` | proposed shift `T` | profile at `T-1` | profile at `T` | failures on `T..600` | repeated but hyperbolic shifts in `0..600` |
|---:|---:|---:|:---:|:---:|:---:|:---|
| 2 | 2 | 32 | `0/2` | `2/2` | none | `0` |
| 2 | 3 | 57 | `0/2` | `2/2` | none | none |
| 2 | 4 | 16 | `0/2` | `2/2` | none | `4,6` |
| 2 | 5 | 41 | `0/2` | `2/2` | none | none |
| 3 | 2 | 120 | `1/3` | `3/3` | none | `4,5,8` |
| 3 | 3 | 184 | `1/3` | `3/3` | none | none |
| 3 | 4 | 63 | `1/3` | `3/3` | none | `1` |
| 3 | 5 | 136 | `1/3` | `3/3` | none | none |
| 4 | 2 | 266 | `2/4` | `4/4` | none | `4` |
| 4 | 3 | 390 | `2/4` | `4/4` | none | none |
| 4 | 4 | 137 | `2/4` | `4/4` | none | none |
| 4 | 5 | 294 | `2/4` | `4/4` | none | none |

Thus the preceding witnesses are genuine failures, not repeated-root edge
cases.  Conversely, every shift listed in the last column is a valid
hyperbolic polynomial with repetition; silently demanding distinct roots
would misclassify it.

## Dong--Ji centers and weak signed values

The script independently evaluated `L` and `H` at every center 1 through 600
and compared their signs with the exact degree-2 and degree-3 root tests at
shift `center-1`.  There were no equivalence mismatches.  The exact boundary
outputs were:

| `k` | LC center `N` | `L(N-1)` | `L(N)` | zeros of `L` in 1..600 | negative centers in `N..600` |
|---:|---:|---:|---:|:---|:---:|
| 2 | 33 | `-220` | `1024` | `1` | none |
| 3 | 58 | `-29106` | `8289792` | none | none |
| 4 | 17 | `-6` | `100` | `5,7` | none |
| 5 | 42 | `-58964` | `1884940` | none | none |

| `k` | cubic center `M` | `H(M-1)` | `H(M)` | zeros of `H` in 1..600 | negative centers in `M..600` |
|---:|---:|---:|---:|:---|:---:|
| 2 | 121 | `-301534413174848` | `2107265809956864` | `5,6,9` | none |
| 3 | 185 | `-1310680468632281655781459808` | `88614532092160000751545216431` | none | none |
| 4 | 64 | `-8504361320448` | `45861400987136` | `2` | none |
| 5 | 137 | `-37782317708538716007968688` | `725817048201140161456941168` | none | none |

Because the inequalities are weak, the listed zero centers pass.  They match
exactly the repeated-root cubic/quadratic shifts after adding one to the
shift.  Each negative value at `T-1` rules out every smaller positive center
cutoff **provided** the full tail from `T` is valid.  This run verifies that
tail only through 600; it does not prove the universal-tail half of
minimality.

## Reproduction, elapsed time, and scope

Run from the repository root:

```console
SAGEDOC_PYTHON=/opt/sage-10.9/bin/python \
  /opt/sage-10.9/bin/python \
  Proofs/Sorry/Mining/Enumerative/CraigPunExperiments.py
```

The preserved successful run (109 stdout lines, SHA-256
`a2a18fda511aa64b50d002d4233ec271e0823effef2afdbdd4600f53c5409ace`)
reported:

```text
coefficient_range=0..604
Jensen_shift_scan=0..600
inequality_center_scan=1..600
dp_elapsed_seconds=0.021412
enumeration_elapsed_seconds=0.232339
product_elapsed_seconds=0.002902
jensen_scan_elapsed_seconds=0.213631
inequality_scan_elapsed_seconds=0.002618
total_elapsed_seconds=0.578372
all_computations_exact=yes
status=PASS
```

The executable used for that capture has SHA-256
`b5153231f80a4183929952ffdeb3a7419ff84c66bc98e4565d3cadbac89f3ce6`.
A second clean execution after setting final file permissions also ended with
`status=PASS` in 0.623210 seconds; elapsed times are diagnostics rather than
mathematical data.

This establishes exact finite agreement for the stated interpreter, objects,
formulas, and ranges.  The primary theorem proves eventual hyperbolicity but
does not give a bound that joins this finite window to infinity.  Therefore
“no failures through 600,” even together with the preceding failures, is
**not** a computational proof that the twelve displayed cutoffs are globally
minimal.  No claim is made about shifts or centers above 600, other `k`,
other degrees, or a uniform cutoff.

## Parent integrated rerun

The parent corrected the source-location comment/report to **Remark1.3 after
Corollary1.2** and strengthened the script to fail unless EACH table predecessor
is nonhyperbolic, the cutoff itself is hyperbolic, and the observed bounded
last-failure+1 equals the displayed cutoff. No formula or range was weakened.
The final executable SHA256 is
`4f764bf3ea991fbf0ebe6b85d91952bb49647d5aece45813c6d9e9301edc6156`.
The actual integrated command above exited0, **status=PASS**, in0.679170seconds,
with all12 predecessor profiles false, cutoff profiles true and no failures
through shift600. The complete109-line log is
`/tmp/enumerative-round3-craigpun-sage.log`, SHA256
`97700ce3b50490e7d4b08fb94bff16bf8c2f13c6b46ec7badec80166ffa42083`.
All original finite limitations remain. Accepted partition and Dong–Ji Sage
experiments were also rerun successfully in the same configured Sage10.9
interpreter; existing known source counterexamples remained present.
