import Mathlib

/-!
A211480: bounded signed triples versus exactly three positive parts.

Source: https://oeis.org/A211480/internal, revision #44 (10 June 2023
08:09:08), fields %N, %C, %F, %O and %E. This is an OEIS record, not a paper.
Israel's 9 June 2023 correction gives offset 0,2: the sequence starts at
n = 0, with values 0,3,8,16,27,40,… . Older one-place indexing must not be
restored just to make a printed formula work.

`S(n) = signedTripleCount n` counts ordered INTEGER triples in inclusive
[-n,n]^3 satisfying w+2x+3y = 1. There is no permutation/sign quotient;
Lean's product is ℤ × (ℤ × ℤ), so triples are stored as (w,(x,y)).
`T(n) = threePartCount n` counts actual `Nat.Partition (4*n+2)` objects
with exactly three POSITIVE parts: unordered, multiplicities permitted,
not compositions, at-most-three parts, or parts including zero. Beck's
23 March 2023 %C conjecture is ∀ n : ℕ, S(n) = T(n), INCLUDING zero.
`partition_conjecture` remains admitted. At zero both counts vanish, proved
independently in `A211480Checks`; at one there are three signed solutions.

Complete conjectural %F inventory, distinct from Beck's structural assertion:
* Barker's conjectural generating function is
  x^2*(3+2*x+3*x^2)/((1−x)^3*(1+x+x^2)). With corrected offset zero its
  x coefficient is 0, whereas S(1) = 3, so the literal OGF is false. It
  starts 0,0,3,8,… . Replacing x^2 by x is a reader correction, not the source.
* Barker's recurrence is S(n) = 2*S(n−1)−S(n−2)+S(n−3)−2*S(n−4)+S(n−5)
  for EVERY n ≥ 5; it is retained as the admitted `barker_recurrence` in
  `A211480Recurrence`, with counts cast to ℤ before arithmetic. A shifted
  false OGF does not itself refute this homogeneous recurrence.
* Etienne's 25 May 2017 compound conjecture prints BOTH expressions:
  S(n) = (8*floor(n/3)*(2*n−3*floor(n/3)−1)
          +3*(1−(−1)^(n+2−floor((n+2)/3))))/2
       = floor((2*n−1)^2/3).
  At n = 1 both expressions give 0 rather than 3. `literalPrintedFormula`
  formalizes only the final expression, using integer subtraction before
  squaring/division, and `literalPrintedFormula_false` proves its negation.
  Exact finite checks evaluated both expressions separately: through n = 100
  they agree and, for positive n, equal S(n−1). This does not prove universal
  agreement of the expressions. The plus-sign floor((2*n+1)^2/3) is a derived
  candidate below, never a silently repaired quotation of the printed formula.
The other %C clauses are not labelled conjectures: Hurt's n > 2 count of
ones across four-part partitions of 4n−4, and Etienne's interleaving
[4k(3k−1),4k(3k+1),3(2k+1)^2] linked to A014642, 8*A005449, 3*A016754.
They were not verified or formalized here. Programs and cross-references
supply no further conjectural assertions.

Universal proof route and precise frontier:
Let P(k) = `A211480Lattice.coinCount k`, the actual number of nonnegative
ordered triples r+2s+3t = k. All coordinates ≤ k, so the finite ranges are
exact, not a recursively defined replacement for S or T. The lattice module
PROVES P(k+6) = P(k)+k+6: split by t = 0, t = 1, t ≥ 2. Slice counts are
floor((k+6)/2)+1 and floor((k+3)/2)+1; subtract two from t in the tail.
Seeds P(0..5) = [1,1,2,3,4,5] give the PROVED residue identity
P(6q+r) = 3q^2+(r+3)q+max(r,1), for r < 6.

For n ≥ 1, shift (w,x,y) to (w+n,x+n,y+n), with inverse subtracting n.
This should biject S's class to triples at weight 6n+1 with all coordinates
≤ 2n. The third bound follows automatically since 3(2n+1) > 6n+1.
`A211480Signed` PROVES the two bad-region bijections: subtract 2n+1 from
r to get weight 4n, or from s to get weight 2n−1. Their intersection is
empty since the first two weighted coordinates would contribute ≥ 6n+3.
UNPAID: the signed-to-bounded-natural bijection and exhaustive Finset
cardinality decomposition establishing the subtraction-free identity
P(6n+1) = S(n)+P(4n)+P(2n−1).

`A211480Support` PROVES T(n) = P(4n−1) for n ≥ 1. It uses
`PartitionConjugation.card_card_parts_eq_eq_card_sup_parts_eq` to exchange
exactly-three-parts with largest-part-three at total 4n+2, then sends a
partition to (count(1),count(2),count(3)−1). The inverse has multiset
replicate r 1 + replicate s 2 + replicate (t+1) 3. Positivity of count(3)
justifies the predecessor; other multiplicities vanish. This is a proved
cardinality bridge, not an assumed identity of differently named objects.

UNPAID final arithmetic: write n = 3q+s, s = 0,1,2. The residue formulas give
(P(4n), P(2n−1), P(4n−1)) respectively as
(12q²+6q+1, 3q²+2q, 12q²+4q),
(12q²+14q+4, 3q²+4q+1, 12q²+12q+3),
(12q²+22q+10, 3q²+6q+3, 12q²+20q+8).
The s = 0 row needs q ≥ 1 to normalize predecessors. Each row sums to
P(6n+1) = 3n²+4n+1. Compare with the unpaid decomposition and cancel the
bad counts in ℕ to get S(n) = P(4n−1) = T(n); handle n = 0 separately.
This also yields floor((2n+1)^2/3), but the route is not yet a Lean proof
of the main conjecture. Supports do not remove its admission by import.
Exact source-object experiments agreed for n = 0..100, all 47 printed terms
n = 0..46, and recurrence indices 5..100; these bounds certify no universal
statement. The literal formula refutation and boundary lemmas, unlike finite
experimental agreement, have proofs independent of the admitted main claim.
-/

set_option autoImplicit false

namespace Sorry.Enumerative.A211480

/-- The signed integer triples `(w, x, y)` in the box `[-n,n]^3` satisfying
`w + 2*x + 3*y = 1`.  The nested product stores a triple as `(w, (x, y))`. -/
noncomputable def signedTriples (n : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  let interval : Finset ℤ := Finset.Icc (-(n : ℤ)) (n : ℤ)
  (interval.product (interval.product interval)).filter fun p =>
    p.1 + 2 * p.2.1 + 3 * p.2.2 = 1

/-- Cardinality of the literal bounded signed-triple class. -/
noncomputable def signedTripleCount (n : ℕ) : ℕ := (signedTriples n).card

/-- The ordinary, unordered partitions of `4*n+2` having exactly three
positive parts (multiplicities are allowed). -/
def threePartPartitions (n : ℕ) : Finset (Nat.Partition (4 * n + 2)) :=
  Finset.univ.filter fun p => p.parts.card = 3

/-- Cardinality of the literal three-part partition class. -/
def threePartCount (n : ℕ) : ℕ := (threePartPartitions n).card

/-- Structural A211480 target, including the boundary case `n = 0`. -/
theorem partition_conjecture (n : ℕ) : signedTripleCount n = threePartCount n := by
  sorry

/-- The literal printed closed formula, interpreted in `ℤ` before converting
back to `ℕ`; in particular, `2*n - 1` is not truncated natural subtraction. -/
def literalPrintedFormula : Prop :=
  ∀ n : ℕ, signedTripleCount n = (((2 * (n : ℤ) - 1) ^ 2 / 3).toNat)

/-- There is no signed triple at radius zero: its only candidate is `(0,0,0)`. -/
theorem signedTripleCount_zero : signedTripleCount 0 = 0 := by
  decide

/-- At radius one, the solutions are exactly three triples. -/
theorem signedTripleCount_one : signedTripleCount 1 = 3 := by
  decide

/-- The literal printed formula is already false at `n = 1`: its right side
is `((2*1-1)^2 / 3).toNat = 0`, while the actual count is `3`. -/
theorem literalPrintedFormula_false : ¬ literalPrintedFormula := by
  intro h
  have h1 := h 1
  rw [signedTripleCount_one] at h1
  norm_num at h1

end Sorry.Enumerative.A211480
