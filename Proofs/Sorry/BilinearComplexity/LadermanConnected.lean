import Sorry.BilinearComplexity.LadermanNineGate

set_option autoImplicit false

/-!
# Issue #17: the connected Laderman tensor A = P1 + ... + P18 (open scaffold)

## Concrete tensor and checked bounds

`connectedTensor ℚ` and `connectedTensor ℂ` are the same fixed integer tensor
viewed over the indicated fields. We reuse all three audited tables in
`LadermanNineGate`; no new factor data are copied. Historical P(k+1) is table
index k. `connectedGates` includes precisely indices 0,...,17, not any of the
five displayed isolates P19,...,P23. `connectedTensor_eq_gate_sum` checks the
bridge to those historical complex gate tensors, and
`connectedTensor_complexification` checks the entrywise ℚ → ℂ base change.
The imported file documents the pinned historical JSON, numbering audit, and
`Programs/BilinearComplexity/check_laderman_nine_gate_sources.py` reproduces it.

The ambient space is `Tensor k 9 9 9`, equivalently k⁹ ⊗ k⁹ ⊗ k⁹ in the
specified bases. Factors are A-input, B-input, C-output; each has row-major
coordinates (11,12,13,21,22,23,31,32,33). There is no factor permutation,
projection, normalization, or output transpose. This is NOT silently identified
with the trace-convention third factor of `matMulTensor`.

The displayed eighteen integer triads prove ordinary rank at most 18 over ℚ
and over ℂ. They also prove complex border rank at most 18. Ordinary `RankLE`
means an exact sum over the stated field, with no closure. Rational factors
provide an upper bound, not rational minimality; complex decompositions need
not descend to ℚ. Complex border rank here means membership in the Euclidean
closure of the ordinary rank locus in `EntryIndex 9 9 9 → ℂ` = ℂ^729, with
the standard complex topology and finite Pi topology. The project's distinct
`BorderRankLE` uses polynomial closure (all field-coefficient polynomials
vanishing on the rank locus). We prove that upper bound too, but do not assume
a reverse closure equivalence. The imported continuity theorem
`borderRankLE_of_mem_closure_rankLocus` allows a polynomial-closure exclusion
to imply a Euclidean exclusion, not conversely by definition.

## Evidence boundary and the still-open target

Checked against the live issue and its sole comment on 2026-11-29:
* https://github.com/thatnealpatel/proofs/issues/17
* https://github.com/thatnealpatel/proofs/issues/17#issuecomment-5321167690

They report a characteristic-zero projected 90 × 90 Koszul map of rank 85
with simple-term rank cap 6: this gives the reported lower bound
ceil(85/6) = 15 for complex border rank of A, hence ordinary complex and
rational rank at least 15. This scaffold does NOT certify that matrix,
projection, simple-term cap, or its bridge to A. The issue's historical
`Adhoc/laderman-19plus4-investigation.md` and
`Adhoc/laderman-branch-F-obstructions.md` are absent from this checkout.
No lower bound 15, 16, 17, or 18 for A is proved here. Existing
`ladermanP7_not_borderRankLE_five` certifies only polynomial-closure exclusion
for its explicitly defined projected rational six-gate tensor, not a bound
for this connected A; the imported nine-gate scaffold certifies upper bounds
only. Neither already proves #17.

Reported single-deletion/tangent tests, local border certificates, bounded
finite-field flip/triple searches, fixed-subtensor issues #14/#15, and literal
13-retained slice-cover issue #16 are nonexhaustive local routes, not a cover
of arbitrary decompositions or degenerations of A. Finite-field obstructions
do not automatically transfer to characteristic zero. The reported frozen
378-variable rank-17 incidence system concerns ordinary rank; even proving
its unit ideal would not automatically exclude border degenerations.

`complexBorderRankEighteenTarget` merely names the missing proposition:
exclude this exact A from the complex Euclidean closure of rank ≤ 17
(the affine secant closure usually denoted sigma_17). It is not assumed or
proved. A characteristic-zero secant equation or generalized-flattening
certificate excluding A would suffice. A complex degeneration of length at
most 17 would refute the border claim; an exact rational or complex
presentation of that length would refute the respective ordinary-rank claim
(and the complex border claim). With the upper bounds, a complex border
lower bound 18 would force ordinary complex and rational rank 18, since
rational presentations extend to ℂ. None of these global lower-bound
endpoints is supplied here.

“Global” here concerns only the fixed partial tensor A, not full M3. Rank
need not add across the five displayed isolates: rank 18 for A would not
prove rank 23 for M3. A rational length-17 witness for A could instead be
concatenated with those five terms to give a length-22 full presentation.
No global M3 bound or additivity theorem is part of this file. Issue #17
remains open. There are no admissions or new axioms in this scaffold.
-/

namespace BilinearComplexity.LadermanConnected

open LadermanNineGate

/-- Historical P1,...,P18, using the audited table's zero-based gate indices. -/
def connectedGates (s : Fin 18) : Fin 23 := s.castLE (by decide)

noncomputable section

/-- The concrete connected tensor over k, via canonical integer coefficient casts. -/
def connectedTensor (k : Type*) [CommRing k] : Tensor k 9 9 9 := fun i j l =>
  ∑ s : Fin 18, (sourceA (connectedGates s) i : k) *
    (sourceB (connectedGates s) j : k) * (sourceC (connectedGates s) l : k)

/-- Exact bridge to the historical P1,...,P18 complex gate tensors, in A/B/output order. -/
theorem connectedTensor_eq_gate_sum :
    connectedTensor ℂ = fun i j l =>
      ∑ s : Fin 18, gateTensor (connectedGates s) i j l := rfl

/-- The rational and complex tensors differ only by the canonical coefficient map. -/
theorem connectedTensor_complexification :
    (fun i j l => (connectedTensor ℚ i j l : ℂ)) = connectedTensor ℂ := by
  funext i j l
  simp only [connectedTensor, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]

/-- The eighteen audited integer triads give an exact presentation over any commutative ring. -/
theorem connected_rankLE_eighteen (k : Type*) [CommRing k] :
    RankLE (connectedTensor k) 18 :=
  ⟨fun s i => (sourceA (connectedGates s) i : k),
    fun s j => (sourceB (connectedGates s) j : k),
    fun s l => (sourceC (connectedGates s) l : k), rfl⟩

/-- Ordinary rational rank upper bound, not a minimality assertion. -/
theorem connected_rational_rank_le_eighteen : rank (connectedTensor ℚ) ≤ 18 :=
  rank_le_of_rankLE (connected_rankLE_eighteen ℚ)

/-- Ordinary complex rank upper bound. -/
theorem connected_complex_rank_le_eighteen : rank (connectedTensor ℂ) ≤ 18 :=
  rank_le_of_rankLE (connected_rankLE_eighteen ℂ)

/-- Polynomial-closure upper bound over ℂ, separate from the Euclidean assertion below. -/
theorem connected_borderRankLE_eighteen : BorderRankLE (connectedTensor ℂ) 18 :=
  (connected_rankLE_eighteen ℂ).borderRankLE

/-- Classical complex border-rank upper bound in the standard entrywise topology. -/
theorem connected_mem_closure_rankLocus_eighteen :
    entries (connectedTensor ℂ) ∈ closure (rankLocus ℂ 9 9 9 18) :=
  subset_closure ⟨connectedTensor ℂ, connected_rankLE_eighteen ℂ, rfl⟩

/-- OPEN: the missing lower bound; a proposition definition, not a theorem or hypothesis. -/
def complexBorderRankEighteenTarget : Prop :=
  entries (connectedTensor ℂ) ∉ closure (rankLocus ℂ 9 9 9 17)

/-! Kernel-checked selector and coordinate regressions, including the first excluded isolate. -/
example : connectedGates 0 = 0 := rfl
example : connectedGates 17 = 17 := rfl
example (s : Fin 18) : (connectedGates s).val < 18 := s.isLt
example : connectedTensor ℚ 0 0 0 = 1 := by
  norm_num [connectedTensor, connectedGates, sourceA, sourceB, sourceC, Fin.sum_univ_succ]
example : connectedTensor ℚ 1 3 0 = 0 := by
  norm_num [connectedTensor, connectedGates, sourceA, sourceB, sourceC, Fin.sum_univ_succ]
example : connectedTensor ℚ 2 6 0 = 1 := by
  norm_num [connectedTensor, connectedGates, sourceA, sourceB, sourceC,
    Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.cons_val_three]
  decide

end
end BilinearComplexity.LadermanConnected
