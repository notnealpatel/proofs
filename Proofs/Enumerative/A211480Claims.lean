module

public import Enumerative.A211480Definitions
public import Enumerative.A211480Signed
public import Enumerative.A211480Support
public import Enumerative.A211480Arithmetic

/-!
# A211480: Beck's three-part partition conjecture

Source: https://oeis.org/A211480/internal, revision #44 (10 June 2023),
%N, %C, %O and %E; source checked against the canonical record again during
this proof completion. The %N counts ordered triples (w,x,y) in [-n,n]^3
with w + 2x + 3y = 1. Beck's %C (23 March 2023) conjectures equality with
the number of partitions of 4n+2 into exactly three parts. Israel's offset
correction gives %O 0,2, so the assertion includes n = 0. Definitions are
literal finite classes: signed integer triples, and unordered multisets of
positive parts with multiplicity. Neither count is defined by a recurrence.

## Proof

Let P(k) count the nonnegative ordered triples r+2s+3t=k. Shifting all signed
coordinates by n identifies the signed box with the class at weight 6n+1
whose first two coordinates are at most 2n; the weight equation forces the
third bound. The two overflow regions are disjoint and have cardinalities
P(4n) and P(2n-1) for n≥1, by subtracting 2n+1 from the relevant coordinate.
Thus P(6n+1)=S(n)+P(4n)+P(2n-1).

The lattice class itself satisfies the proved recurrence P(k+6)=P(k)+k+6,
obtained by splitting its third coordinate into 0, 1, and at least 2.
Its residue formula gives, in the three cases n mod 3,
P(6n+1)=P(4n-1)+P(4n)+P(2n-1). Cancellation yields S(n)=P(4n-1).
Partition conjugation exchanges exactly three parts with largest part three;
the multiplicities (count(1),count(2),count(3)-1) biject this class with the
coin triples of weight 4n-1. This proves T(n)=P(4n-1). At n=0 both literal
classes are empty, handled separately rather than using truncated indices.

Only Beck's structural assertion is claimed here. Barker's literal printed
OGF has an extra factor x at corrected offset zero and does not match the
source count. His homogeneous recurrence remains a separate target in
`Sorry.Enumerative.A211480Recurrence`. Etienne's printed floor formula uses
2n-1 and is false at n=1; its refutation remains in `A211480Definitions`.
Hurt's ones-in-four-part-partitions comment and Etienne's interleaving comment
are not proved here. Exact source-object experiments for n=0..100 are in
`Programs/Enumerative/A211480Experiments.py`; finite checks are not this proof.
-/

public section

set_option autoImplicit false

namespace Enumerative.A211480

/-- Beck's structural conjecture (OEIS A211480, 23 March 2023), including the
corrected offset zero: the ordered signed triples equal the unordered
partitions of 4n+2 into exactly three positive parts. -/
theorem partition_conjecture (n : ℕ) : signedTripleCount n = threePartCount n := by
  rcases n with _ | n
  · rw [signedTripleCount_zero, threePartCount_zero]
  · have hn : 1 ≤ n + 1 := by omega
    rw [A211480Support.threePartCount_eq_coinCount (n + 1) hn]
    have hs := A211480Signed.signed_decomposition (n + 1) hn
    have hc := A211480Arithmetic.coinCount_identity (n + 1) hn
    omega

end Enumerative.A211480
