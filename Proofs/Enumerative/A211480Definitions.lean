module

public import Mathlib

/-!
The literal finite classes in OEIS A211480, revision #44 (10 June 2023),
%N and Beck's %C conjecture (23 March 2023), with corrected offset %O 0,2.
Signed triples are ordered and inclusive in [-n,n]^3; partitions are unordered
multisets of positive parts, with multiplicities. Neither count is defined
by a recurrence. The source's unrelated printed closed formula is retained
and refuted at n = 1, not silently repaired.
-/

@[expose] public section

set_option autoImplicit false

namespace Enumerative.A211480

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


/-- Three positive parts cannot sum to two; this is the source boundary n = 0. -/
theorem threePartPartitions_zero : threePartPartitions 0 = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  simp only [threePartPartitions, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have h : p.parts.card ≤ p.parts.sum := by
    simpa using (Multiset.card_nsmul_le_sum (s := p.parts) (a := 1)
      (fun x hx => Nat.succ_le_iff.mpr (p.parts_pos hx)))
  rw [p.parts_sum] at h
  omega

/-- At n = 0 there are no partitions into three positive parts. -/
theorem threePartCount_zero : threePartCount 0 = 0 := by
  simp [threePartCount, threePartPartitions_zero]

end Enumerative.A211480
