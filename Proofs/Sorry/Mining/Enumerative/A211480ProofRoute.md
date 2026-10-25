# A211480: universal counting route and formalization frontier

This is a **mathematical proof design**, not a claim that Lean has checked the
universal conjecture. It was settled before the auxiliary proof writers were
started. See `Round5Review.md` for precisely which steps were actually encoded,
compiled and axiom-audited. In particular, an admitted main theorem is not made
admission-free by this document.

## Literal objects and the auxiliary finite class

Let `S(n)` count the actual ordered integer triples in `[-n,n]^3` satisfying
`w+2x+3y=1`, and `T(n)` count actual positive unordered partitions of `4n+2`
with exactly three parts. These are the definitions in `A211480Claims.lean`.
For a proof device only, let

`P(k) = #{(r,s,t) in Nat^3 : r+2*s+3*t=k}`.

Each coordinate is at most `k`, so ranges `0,...,k` give exactly this finite
class without extra solutions or duplicates. The auxiliary class does **not**
replace either source count by definition.

## 1. Coin recurrence

For every natural `k`, split the class at weight `k+6` by its last coordinate:

* `t=0`: `s=0,...,(k+6)/2`, and `r=k+6-2*s` is forced;
* `t=1`: `s=0,...,(k+3)/2`, and `r=k+3-2*s` is forced;
* `t>=2`: subtract two from `t`, bijecting with weight `k`.

The two slices have respectively `(k+6)/2+1` and `(k+3)/2+1` elements.
Their sum is `k+6` (check the two parities). Thus

`P(k+6)=P(k)+k+6`.

Initial values at `k=0,...,5` are `[1,1,2,3,4,5]`. Induction gives

`P(6*q+r)=3*q^2+(r+3)*q+d[r]`, for `r<6`,

where `d=[1,1,2,3,4,5]`. The induction increment is
`6*q+r+6`; no asymptotic approximation or floating-point computation enters.

## 2. Shift the signed box, and count its complement

Assume `n>=1`. Add `n` to each signed coordinate. The inverse subtracts `n`.
This bijects the source class with nonnegative triples bounded above by `2*n`
at weight `6*n+1`.

In the unrestricted `P(6*n+1)` class the third coordinate is automatically
at most `2*n`, since `3*(2*n+1)>6*n+1`. The two possible violations are:

* first coordinate at least `2*n+1`: subtracting that threshold from it
  bijects the bad class with `P(4*n)`;
* second coordinate at least `2*n+1`: subtracting the threshold from it
  bijects the bad class with `P(2*n-1)`.

Both violations cannot hold simultaneously: their weighted contribution
would be at least `6*n+3`. Consequently the useful subtraction-free identity is

`P(6*n+1)=S(n)+P(4*n)+P(2*n-1)`.

Here `n>=1` is indispensable for the displayed natural predecessor.

## 3. Bridge to actual partitions

Reuse the accepted `PartitionConjugation` exact-count equivalence between
partitions with exactly three parts and partitions with largest part exactly
three, at total `N=4*n+2`. A partition of largest part three is determined by
its multiplicities of `1,2,3`; the third multiplicity is positive. Put

`r=count(1), s=count(2), t=count(3)-1`.

The total identity is `r+2*s+3*t=N-3`. Conversely the multiset

`replicate r 1 + replicate s 2 + replicate (t+1) 3`

has positive parts, total `r+2*s+3*t+3` and largest part three. Equality of the
multisets in the two inverse composites is proved by equality of every count;
all other counts vanish because parts are positive and at most three. The
positivity of `count(3)` justifies the subtraction/increment inverse.
Thus, for `n>=1`,

`T(n)=P(4*n-1)`.

This paragraph is an explicit equivalence obligation in Lean, not permission
to define `T` as `P` or to assume equal names establish a bridge.

## 4. Residue arithmetic and cancellation

Write `n=3*q+s`, `s=0,1,2`. For `n>=1`, the residue formulas give:

| s | P(4*n) | P(2*n-1) | P(4*n-1) |
|---|---|---|---|
| 0 | 12*q^2+6*q+1 | 3*q^2+2*q | 12*q^2+4*q |
| 1 | 12*q^2+14*q+4 | 3*q^2+4*q+1 | 12*q^2+12*q+3 |
| 2 | 12*q^2+22*q+10 | 3*q^2+6*q+3 | 12*q^2+20*q+8 |

The first row has `q>=1`; only it involves a predecessor in quotient
normalization. Uniformly, `P(6*n+1)=3*n^2+4*n+1`. In each row this is the
sum of all three columns. Compare with the identity in step 2 and cancel
`P(4*n)+P(2*n-1)` in Nat to obtain `S(n)=P(4*n-1)=T(n)`.

At `n=0`, the sole signed candidate is `(0,0,0)`, which fails the equation,
and three positive parts cannot total two. Both counts are zero.

As a separately derived consequence, both counts equal
`floor((2*n+1)^2/3)`. This **plus-sign expression is not the formula printed
in the selected source**. The literal source minus-sign expression is retained
and refuted at `n=1`; correcting it is not silently attributed to the source.

## Evidence limits and next implementation actions

The investigator reported independent Python integer checks of the original
enumerations at `n=0,...,120`, recurrence at `k=0,...,715`, and six residues at
`q=0,...,119` (0.307 seconds, Python 3.12.3). These investigator checks were
not run in Sage and their transient script is not used as the retained
experiment artifact. The separately retained and rerun exact experiment is
`A211480Experiments.py`; only its actual output supports the final finite-check
claims. None of these bounded ranges proves a universal statement.

The proof design makes the main Lean obligations precise: finite slice
bijections and recurrence; the shift plus the two disjoint bad-class
bijections; the actual partition/multiplicity equivalence; six residue
inductions, three-case arithmetic and cancellation; and the offset-zero case.
The final review records which obligations remain unpaid, rather than
presenting this design as a kernel proof or retaining uncompiled scaffolding.
