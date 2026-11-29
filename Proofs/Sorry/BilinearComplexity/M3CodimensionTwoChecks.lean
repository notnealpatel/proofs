import Sorry.BilinearComplexity.M3CodimensionTwo
import Mathlib.Algebra.Field.ZMod

/-!
# Regression and axiom checks for the issue #38 scaffold

These tests establish the representation bridges and satisfiability of their
hypotheses over arbitrary fields, including characteristics 2 and 3. They do
NOT discharge `M3CodimensionTwoLowerBound` or
`M3HyperplaneToTwoPlaneReduction`. The final printed conditional theorem types
and axiom lists are intentionally part of this focused check.
-/

set_option autoImplicit false

namespace BilinearComplexity.M3CodimensionTwoChecks

open scoped Matrix Polynomial

/-- Two independent diagonal normal matrices, for concrete dimension tests. -/
def diagonalNormals {k : Type*} [Field k] :
    Fin 2 → Matrix (Fin 3) (Fin 3) k :=
  ![squareMatrixUnit 0 0, squareMatrixUnit 1 1]

/-- Their literal normal space, not a space merely identified by dimension. -/
def diagonalPlane (k : Type*) [Field k] :
    Submodule k (Matrix (Fin 3) (Fin 3) k) :=
  Submodule.span k (Set.range (diagonalNormals (k := k)))

/-- These normal matrices are independent over every field. -/
theorem diagonalNormals_independent {k : Type*} [Field k] :
    LinearIndependent k (diagonalNormals (k := k)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h00 := congrFun (congrFun hg 0) 0
  have h11 := congrFun (congrFun hg 1) 1
  simp [Fin.sum_univ_two, diagonalNormals, squareMatrixUnit] at h00 h11
  fin_cases i
  · exact h00
  · exact h11

/-- Dimension AND generic normal rank hypotheses have simultaneous witnesses;
the rank >= 18 target is not hidden in the hypotheses. -/
theorem diagonalPlane_hypotheses (k : Type*) [Field k] :
    Module.finrank k (diagonalPlane k) = 2 ∧
      M3NormalRankAtLeastTwo (diagonalPlane k) := by
  constructor
  · change Module.finrank k (Submodule.span k
      (Set.range (diagonalNormals (k := k)))) = 2
    rw [finrank_span_eq_card (diagonalNormals_independent (k := k)), Fintype.card_fin]
  · have h0 : squareMatrixUnit (k := k) 0 0 ∈ diagonalPlane k :=
      Submodule.subset_span ⟨0, rfl⟩
    have h1 : squareMatrixUnit (k := k) 1 1 ∈ diagonalPlane k :=
      Submodule.subset_span ⟨1, rfl⟩
    apply m3NormalRankAtLeastTwo_of_minor
      (squareMatrixUnit 0 0 + squareMatrixUnit 1 1)
      ((diagonalPlane k).add_mem h0 h1) 0 1 0 1
    simp [squareMatrixUnit]

/-- A concrete normal two-plane produces exactly seven allowed first-input
coordinates. This checks the actual trace annihilator, not an unrelated k⁷. -/
example (k : Type*) [Field k] :
    Module.finrank k (m3TraceAnnihilator (diagonalPlane k)) = 7 :=
  finrank_m3TraceAnnihilator_of_two_plane _ (diagonalPlane_hypotheses k).1

/-- No characteristic-2 exception in the stated hypotheses or dimension bridge. -/
example : M3NormalRankAtLeastTwo (diagonalPlane (ZMod 2)) ∧
    Module.finrank (ZMod 2) (m3TraceAnnihilator (diagonalPlane (ZMod 2))) = 7 :=
  ⟨(diagonalPlane_hypotheses _).2,
    finrank_m3TraceAnnihilator_of_two_plane _ (diagonalPlane_hypotheses _).1⟩

/-- No characteristic-3 exception either. -/
example : M3NormalRankAtLeastTwo (diagonalPlane (ZMod 3)) ∧
    Module.finrank (ZMod 3) (m3TraceAnnihilator (diagonalPlane (ZMod 3))) = 7 :=
  ⟨(diagonalPlane_hypotheses _).2,
    finrank_m3TraceAnnihilator_of_two_plane _ (diagonalPlane_hypotheses _).1⟩

/-- Off-diagonal orientation regression: E₀₁ pairs with E₁₀, NOT E₀₁. -/
example (k : Type*) [Field k] :
    m3TraceDual (squareMatrixUnit (k := k) 0 1) (squareMatrixUnit 1 0) = 1 ∧
      m3TraceDual (squareMatrixUnit (k := k) 0 1) (squareMatrixUnit 0 1) = 0 := by
  simp [m3TraceDual_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    squareMatrixUnit, Fin.sum_univ_three]

/-- The zero normal space cannot satisfy the polynomial normal-rank condition. -/
example (k : Type*) [Field k] :
    ¬ M3NormalRankAtLeastTwo (⊥ : Submodule k (Matrix (Fin 3) (Fin 3) k)) := by
  rintro ⟨F, hF, G, hG, i, j, p, q, hminor⟩
  have hF0 : F = 0 := hF
  have hG0 : G = 0 := hG
  simp [hF0, hG0, m3NormalPencil] at hminor

/-- A nonconstant pencil minor is a formal polynomial, in every characteristic. -/
example (k : Type*) [Field k] :
    let F := (squareMatrixUnit (k := k) 0 0)
    let G := (squareMatrixUnit (k := k) 1 1)
    m3NormalPencil F G 0 0 * m3NormalPencil F G 1 1 -
      m3NormalPencil F G 0 1 * m3NormalPencil F G 1 0 = Polynomial.X := by
  simp [m3NormalPencil, squareMatrixUnit]

/-- General polynomial nonvanishing does NOT justify specialization over a
small field. This is a warning regression, not a claim of a discrepancy for
the particular two-plane normal-rank-at-least-two condition. -/
example :
    (Polynomial.X ^ 2 + Polynomial.X : (ZMod 2)[X]) ≠ 0 ∧
      ∀ t : ZMod 2, Polynomial.eval t
        (Polynomial.X ^ 2 + Polynomial.X : (ZMod 2)[X]) = 0 := by
  constructor
  · intro h
    have hc := congrArg (fun p : (ZMod 2)[X] => p.coeff 2) h
    norm_num [Polynomial.coeff_X] at hc
  · intro t
    rw [Polynomial.eval_add, Polynomial.eval_X_pow, Polynomial.eval_X]
    fin_cases t <;> decide

/-- Schoolbook algorithms exist on the actual seven-dimensional restriction,
and the proved fitting-pencil equivalence transports their witnesses. -/
example (k : Type*) [Field k] :
    M3SubspaceRankLE (m3TraceAnnihilator (diagonalPlane k)) 27 :=
  M3SubspaceRankLE.twentySeven _

/-- Test the forward and reverse structural bridge without postulating a
length-17 algorithm or the desired lower bound. -/
example (k : Type*) [Field k] :
    M3SubspaceRankLE (m3TraceAnnihilator (diagonalPlane k)) 28 := by
  let S := m3TraceAnnihilator (diagonalPlane k)
  have hfit := (m3SubspaceRankLE_iff_fittingPencil S 27).mp
    (M3SubspaceRankLE.twentySeven S)
  exact ((m3SubspaceRankLE_iff_fittingPencil S 27).mpr hfit).mono (by omega)

-- Exact open proposition and conditional endpoint signatures.
#print BilinearComplexity.M3CodimensionTwoLowerBound
#print BilinearComplexity.M3HyperplaneToTwoPlaneReduction
#check @m3_hyperplane_lower_bound_of_codimension_two
#check @m3_full_lower_bound_of_codimension_two

-- Inspect all implicit field/type assumptions of the reused candidates.
#check @m3_exists_hyperplane_rankLE_of_rankLE_succ
#check @m3_finrank_range_rightMul_domRestrict_ker_dichotomy
#check @m3_finrank_range_leftMul_domRestrict_ker_dichotomy
#check @M3HyperplaneRankLE.exists_fittingPencil_factorization
#check @m3_repeatedBlock_rank
#check @m3_repeatedBlock_det

-- Audit representation bridges, regression hypotheses, and conditional endpoints.
#print axioms m3TraceDual
#print axioms m3TraceDual_apply
#print axioms mem_m3TraceAnnihilator_iff
#print axioms m3TraceAnnihilator_span_pair
#print axioms m3CodimensionTwoLowerBound_iff_no_fittingPencil
#print axioms finrank_m3TraceAnnihilator_add
#print axioms finrank_m3TraceAnnihilator_of_two_plane
#print axioms m3NormalRankAtLeastTwo_of_minor
#print axioms M3SubspaceRankLE.mono
#print axioms M3SubspaceRankLE.of_le
#print axioms m3SubspaceRankLE_iff_fittingPencil
#print axioms M3SubspaceRankLE.twentySeven
#print axioms diagonalPlane_hypotheses
#print axioms m3_hyperplane_lower_bound_of_codimension_two
#print axioms m3_full_lower_bound_of_codimension_two

-- Audit the reused structural candidates as well as the substitution endpoint.
#print axioms m3DualMatrix_m3MatrixForm
#print axioms m3_exists_hyperplane_rankLE_of_rankLE_succ
#print axioms m3_finrank_range_rightMul_domRestrict_ker_dichotomy
#print axioms m3_finrank_range_leftMul_domRestrict_ker_dichotomy
#print axioms M3HyperplaneRankLE.exists_fittingPencil_factorization
#print axioms m3_repeatedBlock_rank
#print axioms m3_repeatedBlock_det

end BilinearComplexity.M3CodimensionTwoChecks
