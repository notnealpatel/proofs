import Enumerative.A211480Claims

/-!
Barker's literal recurrence for the actual A211480 signed-box count.

Source: https://oeis.org/A211480/internal, revision #44 (10 June 2023
08:09:08), %F conjectural Barker block. At corrected offset 0,2 the formula
is a(n) = 2a(n−1)−a(n−2)+a(n−3)−2a(n−4)+a(n−5), for every n ≥ 5.
`a` here is the finite signed-triple cardinality from `A211480Claims`, not
a sequence defined by this recurrence. Every count is cast to ℤ before
arithmetic; only index subtraction is natural. The inclusive boundary n = 5
uses a(0) and is legal. The theorem remains admitted.

The same source block's literal OGF has an extra factor x at the corrected
offset and is false at coefficient one. That indexing error does not refute
this homogeneous recurrence. Exact checks of original objects at n = 5..100
show no failure but are not universal evidence. A proof route is to use the now-proved signed-to-coin decomposition in
`Enumerative.A211480Signed`, obtain the degree-two period-three
quasipolynomial from the proved coin residue formula, and verify the displayed
integer identity in the three n mod 3 cases, including n = 5. The structural
partition theorem is now proved in `Enumerative.A211480Claims`; this separate
recurrence remains admitted. Its expected annihilator has OGF denominator
(1−x)^3*(1+x+x²) = 1−2x+x²−x³+2x⁴−x⁵.
-/

set_option autoImplicit false

namespace Sorry.Enumerative.A211480

open _root_.Enumerative.A211480

/-- Barker's literal recurrence for the actual A211480 signed-triple count,
with genuine integer subtraction and the inclusive legal boundary `n = 5`. -/
theorem barker_recurrence (n : ℕ) (hn : 5 ≤ n) :
    (signedTripleCount n : ℤ) =
      2 * (signedTripleCount (n - 1) : ℤ) - (signedTripleCount (n - 2) : ℤ) +
        (signedTripleCount (n - 3) : ℤ) - 2 * (signedTripleCount (n - 4) : ℤ) +
        (signedTripleCount (n - 5) : ℤ) := by
  sorry

end Sorry.Enumerative.A211480
