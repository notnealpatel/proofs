# Exact bounded experiments for the power-partition and m-ary tables

This report audits the two conjectural equality/failure tables in lines 440–624 of the supplied source for arXiv:2404.03153, and the stated log-concavity cutoffs for square and cube partitions.  The source file used was

```text
/tmp/yah/dl/01a17150-ed55-71aa-ab8a-e84987b5d2e7/arXiv-2404-03153/paper.tex
SHA256 350b291c53d0ecb0b1ca5b8590b9fab50d6001578ca44718a8a78bf450ea6a8e
```

The executable experiment is [`Experiments.py`](Experiments.py).  It does not formalize any of these results in Lean.

## Definitions and conventions

The experiment uses the source definitions literally:

\[
p^k(n)=[q^n]\prod_{j\geq1}(1-q^{j^k})^{-1},\qquad
b^m(n)=[q^n]\prod_{j\geq0}(1-q^{m^j})^{-1}.
\]

Thus parts may repeat, the order of parts is irrelevant, and the empty partition gives count 1 at `n=0`.  The exact integer dynamic program starts with `counts[0] = 1`, loops over each *distinct denomination* on the outside, and loops over increasing totals on the inside.  It therefore counts unordered partitions rather than compositions.

For a pair `(x,y)`, the audited sign is

```text
delta = count[x] * count[y] - count[x+y]
equality: delta = 0; failure: delta < 0; strict success: delta > 0.
```

Searches use the source domain `1 <= x <= y`; pairs are visited lexicographically.  Consequently, “smallest” below means smallest in lexicographic `(x,y)` order (and bases `m=2,3,4,5` in increasing order when comparing the entire m-ary table).

## Environment and API check

The run used Sage's Python directly:

```sh
SAGEDOC_PYTHON=/opt/sage-10.9/bin/python \
  /opt/sage-10.9/bin/python \
  Proofs/Sorry/Mining/Enumerative/Experiments.py
```

Recorded identity:

```text
sys.executable=/opt/sage-10.9/bin/python
Sage=10.9
SAGEDOC_PYTHON=/opt/sage-10.9/bin/python
```

The documentation query was made with the required explicit environment:

```sh
SAGEDOC_PYTHON=/opt/sage-10.9/bin/python sagedoc Partitions
```

It returned the exact public object `sage.combinat.partition.Partitions`.  Its documentation says that `Partitions(n, parts_in=S)` restricts every part to the pairwise-distinct positive integers in `S`.  It also says that `max_slope=-1` means *distinct parts*, so that option is irrelevant here and was not used.

As an independent small-object validation, the program compared the coin-change DP with actual iteration of every object in `Partitions(n, parts_in=allowed)` for every `n=0,...,30` in the seven families `p^1,p^2,p^3,b^2,b^3,b^4,b^5`: **217 comparisons, 0 mismatches**.  This checks actual partition objects rather than calling a second wrapper around the recurrence.

## Counterexample-first conclusions

### Table 2: square-power partitions

The entire table classifier (listed equalities, the three complement-style failure rows, the finite failure rows, and strict success everywhere else) agrees with exact counts throughout

```text
1 <= m <= n <= 250.
```

There are 31,375 ordered-domain pairs in this triangle.  Their actual signs are:

```text
equality 33; failure 741; strict success 30,601; classification mismatches 0.
```

This is bounded agreement, not a proof of the full conjecture.  The source's failure-row exclusions include three constants outside its own `n>=m` domain: `(m,n)=(2,1),(3,1),(3,2)`.  They are reported but do not affect the ordered-domain audit.

### Table 4: m-ary partitions is false

The smallest counterexample to the table's complete classification is

\[
(m,\alpha,\beta)=(2,1,1).
\]

Exact counts are

\[
b^2(1)=1,\qquad b^2(2)=2,
\]

so

\[
b^2(1)b^2(1)-b^2(2)=1\cdot1-2=-1.
\]

This is a **failure**, but the `b^2` failure column lists only `alpha=3, beta=3,5,7`; hence `(1,1)` is unlisted and would be classified as strict success.  More generally, within `1 <= alpha <= beta <= 250`, all 125 pairs `(1,beta)` with odd `beta` are omitted failures.  No literally listed `b^2` equality/failure claim has the wrong sign; rather, the purported complete list is incomplete.

The source table also contradicts its heading `beta >= alpha`.  The literal out-of-order entries are:

```text
b^3 equality: (8,7)
b^3 failure:  (5,4)
b^5 equality: (7,6), (8,6), (8,7), (9,6), (9,7), (9,8)
```

The program tests two interpretations separately rather than silently repairing the source.

1. **Enforce the heading and discard rows violating it.**
   * `b^3` then has two classification errors: `(4,5)` is an omitted failure (`2*2-5=-1`), and `(7,8)` is an omitted equality (`3*3-9=0`).
   * `b^5` then has two classification errors.  The first is the omitted equality `(6,9)`, where `2*2-4=0`; the other is the falsely claimed equality `(7,7)`, where `2*2-3=1`.
2. **Proposed symmetry repair:** transpose every out-of-order row, since the product is symmetric.  This repairs both `b^3` ordering errors, but is not enough to repair `b^5`.  The `b^5` rectangular line falsely calls all of `(6,7)`, `(6,8)`, and `(7,7)` equalities; in every case the exact difference is `2*2-3=1`, so the inequality is strict.

Testing every claim literally, including the out-of-order ones, finds three false literal `b^5` equality claims:

```text
(7,6): b5(7)*b5(6)-b5(13) = 2*2-3 = 1
(7,7): b5(7)*b5(7)-b5(14) = 2*2-3 = 1
(8,6): b5(8)*b5(6)-b5(14) = 2*2-3 = 1
```

The bounded classifier summary is:

| base | actual equality | actual failure | actual strict | heading-domain mismatches | symmetry-repaired mismatches |
|---:|---:|---:|---:|---:|---:|
| 2 | 128 | 128 | 31,119 | 125 | 125 |
| 3 | 252 | 254 | 30,869 | 2 | 0 |
| 4 | 390 | 373 | 30,612 | 0 | 0 |
| 5 | 504 | 496 | 30,375 | 2 | 3 |

Each row covers all 31,375 pairs with `1 <= alpha <= beta <= 250`.  These finite results refute the table as written, but do not propose that the observed corrected classifications persist beyond the bound.

## Source examples at n=4

Actual Sage object enumeration reproduces every displayed source example:

```text
p^1(4)=5: [[4], [3,1], [2,2], [2,1,1], [1,1,1,1]]
p^2(4)=2: [[4], [1,1,1,1]]
p^k(4)=1 for tested k=3,...,6: [[1,1,1,1]]

b^2(4)=4: [[4], [2,2], [2,1,1], [1,1,1,1]]
b^3(4)=2: [[3,1], [1,1,1,1]]
b^4(4)=2: [[4], [1,1,1,1]]
b^m(4)=1 for tested m=5,...,10: [[1,1,1,1]]
```

For every `k>=3`, no positive `k`-th power other than 1 is at most 4; similarly, for every `m>=5`, no power `m^j` other than 1 is at most 4.  Thus the symbolic tails of the two source examples also follow directly from the definitions, rather than merely from testing the displayed finite representatives.

## Log-concavity cutoffs

For centers `n`, the exact test is

\[
D_k(n)=p^k(n)^2-p^k(n-1)p^k(n+1).
\]

A negative value is a log-concavity failure.  The source defines `N_k` so that all centers `n>N_k` are log-concave.

* `k=2`: centers `1..2041` were tested.  There are 421 failures, the last is exactly `n=1041`, and
  `D_2(1041) = -5695922185615`.  There are no failures on `1042..2041`; the minimum difference on that post-threshold interval is the positive integer `2684048957073`.
* `k=3`: centers `1..16655` were tested.  There are 5,505 failures, the last is exactly `n=15655`, and
  `D_3(15655) = -434145527131309396`.  There are no failures on `15656..16655`; the minimum difference on that post-threshold interval is the positive integer `149798519314586208`.

A failure at each proposed `N_k` shows that no smaller cutoff can work.  The subsequent 1,000 successful centers support the proposed cutoff only on the stated finite window; computation alone does **not** establish that all larger centers remain log-concave.

The experiment deliberately does not run the much larger proposed cutoffs for `k=4,5,6`.

## Complete recorded run

```text
ENVIRONMENT
  sys.executable=/opt/sage-10.9/bin/python
  expected_executable=/opt/sage-10.9/bin/python
  executable_matches=True
  Sage=10.9
  SAGEDOC_PYTHON=/opt/sage-10.9/bin/python
TABLE 2: square-power partitions (counterexample-first)
  ordered search: 1 <= m <= n <= 250; pair order is lexicographic (m,n)
  actual sign totals: {'equality': 33, 'failure': 741, 'strict': 30601}
  classification mismatches: 0
  first mismatch: none in the bounded search
  source exclusion constants outside n>=m: [(2, 1), (3, 1), (3, 2)]
  elapsed_seconds: 0.007924
TABLE 4: m-ary partitions (counterexample-first)
  ordered search for each base: 1 <= alpha <= beta <= 250; pair order is lexicographic (alpha,beta)
  b^2: literal claimed equality=128, failure=3; actual sign totals={'equality': 128, 'failure': 128, 'strict': 31119}
    literal falsely claimed rows=0: []
    out-of-order literal source entries=[]
    heading-domain classification mismatches=125; first=(1, 1, 'strict', 'failure', 1, 1, 2, -1)
    symmetry-canonicalized repair mismatches=125; first=(1, 1, 'strict', 'failure', 1, 1, 2, -1)
  b^3: literal claimed equality=252, failure=254; actual sign totals={'equality': 252, 'failure': 254, 'strict': 30869}
    literal falsely claimed rows=0: []
    out-of-order literal source entries=[('equality', 8, 7), ('failure', 5, 4)]
    heading-domain classification mismatches=2; first=(4, 5, 'strict', 'failure', 2, 2, 5, -1)
    symmetry-canonicalized repair mismatches=0; first=none in the bounded search
  b^4: literal claimed equality=390, failure=373; actual sign totals={'equality': 390, 'failure': 373, 'strict': 30612}
    literal falsely claimed rows=0: []
    out-of-order literal source entries=[]
    heading-domain classification mismatches=0; first=none in the bounded search
    symmetry-canonicalized repair mismatches=0; first=none in the bounded search
  b^5: literal claimed equality=510, failure=496; actual sign totals={'equality': 504, 'failure': 496, 'strict': 30375}
    literal falsely claimed rows=3: [(7, 6, 'equality', 'strict', 2, 2, 3, 1), (7, 7, 'equality', 'strict', 2, 2, 3, 1), (8, 6, 'equality', 'strict', 2, 2, 3, 1)]
    out-of-order literal source entries=[('equality', 7, 6), ('equality', 8, 6), ('equality', 8, 7), ('equality', 9, 6), ('equality', 9, 7), ('equality', 9, 8)]
    heading-domain classification mismatches=2; first=(6, 9, 'strict', 'equality', 2, 2, 4, 0)
    symmetry-canonicalized repair mismatches=3; first=(6, 7, 'equality', 'strict', 2, 2, 3, 1)
    all canonicalized-repair mismatches=[(6, 7, 'equality', 'strict', 2, 2, 3, 1), (6, 8, 'equality', 'strict', 2, 2, 3, 1), (7, 7, 'equality', 'strict', 2, 2, 3, 1)]
  global first mismatch (base,alpha,beta,...): (2, 1, 1, 'strict', 'failure', 1, 1, 2, -1)
  elapsed_seconds: 0.038774
INDEPENDENT SMALL-OBJECT VALIDATION
  DP versus iteration of Partitions(n, parts_in=allowed), n=0..30
  families: p^1,p^2,p^3,b^2,b^3,b^4,b^5; comparisons=217; mismatches=0
  max_slope=-1 was not used: it would require distinct parts.
  elapsed_seconds: 0.174843
SOURCE n=4 EXAMPLES
  p^1(4)=5: [[4], [3, 1], [2, 2], [2, 1, 1], [1, 1, 1, 1]]
  p^2(4)=2: [[4], [1, 1, 1, 1]]
  p^3(4)=1: [[1, 1, 1, 1]]
  p^4(4)=1: [[1, 1, 1, 1]]
  p^5(4)=1: [[1, 1, 1, 1]]
  p^6(4)=1: [[1, 1, 1, 1]]
  b^2(4)=4: [[4], [2, 2], [2, 1, 1], [1, 1, 1, 1]]
  b^3(4)=2: [[3, 1], [1, 1, 1, 1]]
  b^4(4)=2: [[4], [1, 1, 1, 1]]
  b^5(4)=1: [[1, 1, 1, 1]]
  b^6(4)=1: [[1, 1, 1, 1]]
  b^7(4)=1: [[1, 1, 1, 1]]
  b^8(4)=1: [[1, 1, 1, 1]]
  b^9(4)=1: [[1, 1, 1, 1]]
  b^10(4)=1: [[1, 1, 1, 1]]
  elapsed_seconds: 0.000148
LOG-CONCAVITY THRESHOLD AUDIT
  k=2: tested centers 1..2041; failures=421; last_failure=1041; claimed_N=1041
    delta_at_N=-5695922185615; failures_on_N+1..end=0; minimum_delta_after_N=2684048957073
    equality_centers=[1, 2, 5, 6, 10, 14]
  k=3: tested centers 1..16655; failures=5505; last_failure=15655; claimed_N=15655
    delta_at_N=-434145527131309396; failures_on_N+1..end=0; minimum_delta_after_N=149798519314586208
    equality_centers=[1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 25, 28, 29, 30, 33, 36, 37, 38, 41, 44, 45, 46, 49, 52, 57, 60, 65, 68, 73, 76, 84, 92, 100]
  elapsed_seconds: 0.024565
TOTAL elapsed_seconds: 0.246533
```
