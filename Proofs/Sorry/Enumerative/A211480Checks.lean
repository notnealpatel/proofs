import Sorry.Enumerative.A211480Claims

/-!
A211480 boundary proofs independent of the universal admission.

Kernel reduction lists exactly the three radius-one signed triples.
Partition positivity implies parts.card ≤ parts.sum, so three positive
parts cannot total two. Together with `signedTripleCount_zero`, this proves
the structural equality at n = 0 without invoking `partition_conjecture`.
The final commands inspect transitive dependencies of the target, literal
formula refutation and boundary supports; they do not prove an infinite tail.
-/

set_option autoImplicit false

namespace Sorry.Enumerative.A211480Checks

open Sorry.Enumerative.A211480

/-- The radius-one signed class is explicit, with order retained. -/
theorem signedTriples_one : signedTriples 1 =
    {(-1, (1, 0)), (1, (0, 0)), (0, (-1, 1))} := by
  decide

/-- Three positive parts cannot have total two. This uses the actual partition
positivity invariant, not a replacement recurrence. -/
theorem threePartPartitions_zero : threePartPartitions 0 = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  simp only [threePartPartitions, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have h : p.parts.card ≤ p.parts.sum := by
    simpa using (Multiset.card_nsmul_le_sum (s := p.parts) (a := 1)
      (fun x hx => Nat.succ_le_iff.mpr (p.parts_pos hx)))
  rw [p.parts_sum] at h
  omega

/-- The actual partition count also vanishes at the retained offset zero. -/
theorem threePartCount_zero : threePartCount 0 = 0 := by
  simp [threePartCount, threePartPartitions_zero]

/-- The structural equality at zero is proved without invoking the admitted
universal assertion. -/
theorem partition_conjecture_zero : signedTripleCount 0 = threePartCount 0 := by
  rw [signedTripleCount_zero, threePartCount_zero]

end Sorry.Enumerative.A211480Checks

#print axioms Sorry.Enumerative.A211480.partition_conjecture
#print axioms Sorry.Enumerative.A211480.signedTripleCount_zero
#print axioms Sorry.Enumerative.A211480.signedTripleCount_one
#print axioms Sorry.Enumerative.A211480.literalPrintedFormula_false
#print axioms Sorry.Enumerative.A211480Checks.signedTriples_one
#print axioms Sorry.Enumerative.A211480Checks.threePartPartitions_zero
#print axioms Sorry.Enumerative.A211480Checks.threePartCount_zero
#print axioms Sorry.Enumerative.A211480Checks.partition_conjecture_zero
