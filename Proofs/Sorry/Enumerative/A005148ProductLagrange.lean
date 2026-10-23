import Sorry.Enumerative.A005148ProductSeries
import Sorry.Enumerative.A005148InverseSeries
import Sorry.Enumerative.A005148Lagrange

set_option autoImplicit false

namespace Candidates.A005148Cloitre

open PowerSeries

/-- The Lagrange diagonal for the twenty-fourth power of the fixed odd product
is exactly the series of the original finite-product coefficients, including degree zero. -/
theorem oddProduct_diagonal_eq_coeffProd :
    mk (fun n => coeff n ((oddProductSeries ^ 24) ^ n)) =
      mk (fun n => (coeffProd n : ℚ)) := by
  ext n
  simp only [coeff_mk, ← pow_mul]
  exact coeff_oddProductSeries_pow_coeffProd n

/-- Every zero-constant-term solution for the actual odd product satisfies the
logarithmic-derivative identity with the original finite-product coefficient series. -/
theorem oddProduct_lagrange (w : PowerSeries ℚ)
    (hw0 : constantCoeff w = 0)
    (hw : w = X * (oddProductSeries ^ 24).subst w) :
    w * mk (fun n => (coeffProd n : ℚ)) = X * derivative ℚ w := by
  have hPhi : constantCoeff (oddProductSeries ^ 24) = 1 := by
    simp [constantCoeff_oddProductSeries]
  have hdiag := A005148Lagrange.diagonal_lagrange
    (oddProductSeries ^ 24) w hPhi hw0 hw
  rw [oddProduct_diagonal_eq_coeffProd] at hdiag
  exact hdiag

/-- There exists a normalized inverse series for the actual fixed odd product;
it satisfies the diagonal Lagrange identity with the unchanged original `coeffProd`. -/
theorem exists_oddProduct_lagrange :
    ∃ w : PowerSeries ℚ, constantCoeff w = 0 ∧ coeff 1 w = 1 ∧
      w = X * (oddProductSeries ^ 24).subst w ∧
      w * mk (fun n => (coeffProd n : ℚ)) = X * derivative ℚ w := by
  have hPhi : constantCoeff (oddProductSeries ^ 24) = 1 := by
    simp [constantCoeff_oddProductSeries]
  obtain ⟨w, hw0, hw, hw1⟩ :=
    A005148InverseSeries.exists_inverse_series (oddProductSeries ^ 24) hPhi
  exact ⟨w, hw0, hw1, hw, oddProduct_lagrange w hw0 hw⟩

example : coeff 0 (mk (fun n => (coeffProd n : ℚ))) = 1 := by
  simp [coeffProd]

example : ∃ w : PowerSeries ℚ, constantCoeff w = 0 ∧ coeff 1 w = 1 ∧
    w = X * (oddProductSeries ^ 24).subst w := by
  obtain ⟨w, hw0, hw1, hw, _⟩ := exists_oddProduct_lagrange
  exact ⟨w, hw0, hw1, hw⟩

end Candidates.A005148Cloitre
