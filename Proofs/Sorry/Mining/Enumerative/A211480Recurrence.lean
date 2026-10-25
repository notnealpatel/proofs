/-
Coverage correction to the accepted ROUND5 inventory, not a new mining round.
Source: OEIS A211480 internal revision #44 (2023-06-10 08:09:08),
A211480Canonical.html line 148, Barker's conjectural %F block.

The source states a(n) = 2*a(n-1) - a(n-2) + a(n-3) - 2*a(n-4)
+ a(n-5) for n>=5. Reuse the actual signed-box cardinality, not a sequence
specified by this recurrence. Every count is cast to Int before arithmetic;
only index subtraction is natural, and n>=5 makes every index legal.
This is an admitted source statement, not a completed proof.
-/
import Sorry.Mining.Enumerative.A211480Claims

set_option autoImplicit false

namespace Mining.Enumerative.A211480

/-- Barker's literal recurrence for the actual A211480 signed-triple count,
with genuine integer subtraction and the inclusive legal boundary `n = 5`. -/
theorem barker_recurrence (n : ℕ) (hn : 5 ≤ n) :
    (signedTripleCount n : ℤ) =
      2 * (signedTripleCount (n - 1) : ℤ) - (signedTripleCount (n - 2) : ℤ) +
        (signedTripleCount (n - 3) : ℤ) - 2 * (signedTripleCount (n - 4) : ℤ) +
        (signedTripleCount (n - 5) : ℤ) := by
  sorry

end Mining.Enumerative.A211480
