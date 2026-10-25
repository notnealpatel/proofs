# Dong--Ji distinct-part quartic-invariant experiment

This is a reproducible, exact, finite audit of the final conjecture in Janet
J. W. Dong and Kathy Q. Ji, *Higher Order Turán Inequalities for the Distinct
Partition Function* (arXiv:2303.05243).  The executable artifact is
[`DongJiExperiments.py`](DongJiExperiments.py).

## Source statement and conventions

The selected source is
`/tmp/yah/dl/01a17150-ed55-71aa-ab8a-e84987b5d2e7/arXiv-2303-05243/paper.tex`.
Around lines 131--140 it defines `q(n)` to be the number of partitions of `n`
into distinct positive parts and gives

\[
 \sum_{n\geq0}q(n)x^n=\prod_{j\geq1}(1+x^j).
\]

Thus `q(0)=1`: the constant term represents the empty partition.  The final
conjecture around lines 1183--1203 defines, for
\((a_0,a_1,a_2,a_3,a_4)=(q(n-1),q(n),q(n+1),q(n+2),q(n+3))\),

\[
\begin{aligned}
 A&=a_0a_4-4a_1a_3+3a_2^2,\\
 B&=-a_0a_2a_4+a_2^3+a_0a_3^2+a_1^2a_4-2a_1a_2a_3,\\
 I&=A^3-27B^2,
\end{aligned}
\]

and conjectures strict positivity of `A`, `B`, and `I` from centers 230, 272,
and 267, respectively.  The experiment transcribes these signs and offsets
literally.  A zero counts as a failure of strict positivity.

There are two harmless-or-correctable inconsistencies in the source's small
example, and they were not silently incorporated into the enumerator:

* The prose describes a partition as a nondecreasing list, while every
  displayed partition is decreasing.  Reversing a list does not affect the
  unordered object or its count.  Sage uses decreasing lists.
* The displayed eight-item list for `q(9)` contains `(5,3)` and `(5,2,1)`,
  both of which sum to 8.  Actual enumeration replaces these with `(5,4)` and
  `(5,3,1)`.  The stated count `q(9)=8` is nevertheless correct.  The script
  audits and prints both the literal source list and the actual list.

## Documented Sage conventions

Sage was not inferred from `PATH`.  Documentation was queried against the
specified interpreter:

```console
SAGEDOC_PYTHON=/opt/sage-10.9/bin/python \
  /home/exedev/bin/sagedoc Partitions
SAGEDOC_PYTHON=/opt/sage-10.9/bin/python \
  /home/exedev/bin/sagedoc PolynomialRing
```

The exact public `sage.all.Partitions` documentation says that
`Partitions(n, max_slope=-1)` yields partitions into distinct parts and gives
`Partitions(7, max_slope=-1).list()` as an example.  It also documents that
`Partitions(n)` is the class of integer partitions of `n`.  The
`PolynomialRing` documentation says that `PolynomialRing(ZZ, "x")` constructs
a univariate polynomial ring over the integer ring.  Those are the APIs used
below; no constructor behavior was guessed.

## Algorithms and independent checks

The main table computes coefficients through `q(2003)`, since center 2000
uses `q(2003)`.  Starting with `q[0]=1`, it processes each allowed part once
and updates target sums in **descending** order.  After processing part `j`,
the entries count subsets of `{1,...,j}` by their sums.  This is unordered
subset/partition counting, and descending order prevents a part from being
used more than once.

Three small checks guard the interpretation:

1. Direct hand lists for sizes 0 through 5 agree object-for-object with Sage
   iteration, including the single empty partition at size 0.
2. For every size 0 through 35, the DP count agrees with iteration over the
   actual objects in `Partitions(n, max_slope=-1)`.  This is not merely a
   second wrapper around the DP.
3. In Sage's exact ring `ZZ[x]`, the coefficients through degree 35 of
   `prod(1 + x^j, j=1..35)` agree with the DP.  Terms with `j>35` cannot affect
   those coefficients.

The common checked list for sizes 0 through 35 was

```text
[1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12, 15, 18,
 22, 27, 32, 38, 46, 54, 64, 76, 89, 104, 122, 142,
 165, 192, 222, 256, 296, 340, 390, 448, 512, 585]
```

There were no hand-object, Sage-enumeration, or polynomial-coefficient
mismatches.

## Executed invariant scan

All centers `1 <= n <= 2000` were evaluated with arbitrary-precision integers.
The scan looked for nonpositive values first, split zeros from negatives, and
then checked whether any failure lay at or above the conjectured threshold.

| invariant | negatives in 1..2000 | zeros | last nonpositive | observed positive tail through 2000 | failures in claimed range |
|---|---:|---|---:|---:|---|
| `A` | 135 | `n=5` | 229 | 230..2000 | none |
| `B` | 147 | `n=5,10` | 271 | 272..2000 | none |
| `I` | 172 | `n=5,6` | 266 | 267..2000 | none |

The complete compact index lists of negative and nonpositive centers are
printed by the executable.  In particular, zeros are not hidden as successes.
The many nonpositive values below the conjectured thresholds are failures of
strict positivity at those centers, but are **not counterexamples** to the
source's stated ranges.  Within the executed region, each proposed threshold
is sharp because its immediately preceding center is negative.

### Exact boundary witnesses

The five-entry windows and the relevant invariant values at each proposed
threshold and its predecessor were:

| invariant and center | `(q(n-1),q(n),q(n+1),q(n+2),q(n+3))` | exact value |
|---|---|---:|
| `A(229)` | `(2509198528,2655684608,2810394454,2973772212,3146284870)` | `-38731505876` |
| `A(230)` | `(2655684608,2810394454,2973772212,3146284870,3328423936)` | `1524915652000` |
| `B(271)` | `(24782061070,26114971540,27517053882,28991772486,30542758738)` | `-3338343557197172792` |
| `B(272)` | `(26114971540,27517053882,28991772486,30542758738,32173819904)` | `78009851911057862200` |
| `I(266)` | `(19044644146,20078303620,21166075136,22310691192,23515017984)` | `-220364919982282398225048306389234663424` |
| `I(267)` | `(20078303620,21166075136,22310691192,23515017984,24782061070)` | `6167106456720870242150415091465643150848` |

For additional diagnostic reproducibility, the executable prints all three
invariants at every one of these boundary centers, not only the table's
relevant invariant.

## Environment, command, and diagnostics

The retained script SHA-256 for this run was
`ea17d99f958ac2c40c68c71a838605e16124457a171121397f0028a4c3310d9f`.
It was run from the repository root as follows; the `/usr/bin/time` wrapper is
optional and does not alter the experiment.

```console
/usr/bin/time -f '\nexternal_elapsed=%e sec\nmax_rss=%M KiB\nexit_status=%x' \
  /opt/sage-10.9/bin/python \
  Proofs/Sorry/Mining/Enumerative/DongJiExperiments.py \
  > /tmp/DongJiExperiments.out \
  2> /tmp/DongJiExperiments.err
```

Recorded environment and diagnostics:

```text
sys.executable=/opt/sage-10.9/bin/python
python=3.14.7 | packaged by conda-forge | (main, Sep  2 2026, 21:08:32) [GCC 15.3.0]
sage=10.9
platform=Linux-6.12.113-x86_64-with-glibc2.39
center_range=1..2000
q_range=0..2003
small_enumeration_range=0..35
dp_elapsed_seconds=0.096716
enumeration_elapsed_seconds=0.152862
polynomial_elapsed_seconds=0.000556
scan_elapsed_seconds=0.003701
total_elapsed_seconds=0.256507
external_elapsed=1.11 sec
max_rss=220036 KiB
exit_status=0
status=PASS
```

A mismatch in any independent `q(n)` check or any nonpositive value within a
claimed range makes the script exit nonzero after printing diagnostics.

## Scope of the conclusion

This run establishes exact finite statements only:

\[
\begin{aligned}
 A(n)&>0 &&(230\leq n\leq2000),\\
 B(n)&>0 &&(272\leq n\leq2000),\\
 I(n)&>0 &&(267\leq n\leq2000).
\end{aligned}
\]

It also establishes that the respective preceding centers 229, 271, and 266
are negative under the source's literal indexing.  It does **not** prove
positivity at any center above 2000, eventual positivity, or the universal
conjecture.  Absence of counterexamples in these finite ranges is bounded
computational evidence, not a proof.
