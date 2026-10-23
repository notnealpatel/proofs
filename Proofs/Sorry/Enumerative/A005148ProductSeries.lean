import Sorry.Enumerative.A005148Cloitre

set_option autoImplicit false

namespace Candidates.A005148Cloitre

open Polynomial Finset

/-- The formal odd-factor product, defined by its stabilized polynomial coefficients. -/
noncomputable def oddProductSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    (((∏ j ∈ range n, (1 + X ^ (2 * j + 1) : ℤ[X])).coeff n : ℤ) : ℚ)

example : PowerSeries.coeff 0 oddProductSeries = 1 := by
  simp [oddProductSeries]

example : PowerSeries.coeff 1 oddProductSeries = 1 := by
  simp [oddProductSeries, Polynomial.coeff_one]

/-- Agreement of coefficients through degree `n` is preserved by every natural power. -/
theorem coeff_pow_eq_of_coeff_eq {R : Type*} [CommSemiring R]
    {f g : PowerSeries R} {n : ℕ}
    (h : ∀ i, i ≤ n → PowerSeries.coeff i f = PowerSeries.coeff i g) (k : ℕ) :
    PowerSeries.coeff n (f ^ k) = PowerSeries.coeff n (g ^ k) := by
  suffices hk : ∀ i, i ≤ n → PowerSeries.coeff i (f ^ k) =
      PowerSeries.coeff i (g ^ k) from hk n le_rfl
  induction k with
  | zero => intro i hi; rfl
  | succ k ih =>
    intro i hi
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro p hp
    have hp' : p.1 + p.2 = i := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [ih p.1 (by omega), h p.2 (by omega)]

/-- In degrees at most `N`, the formal product equals the finite product with `N` factors. -/
theorem coeff_oddProductSeries_eq {n N : ℕ} (hN : n ≤ N) :
    PowerSeries.coeff n oddProductSeries =
      (((∏ j ∈ range N, (1 + X ^ (2 * j + 1) : ℤ[X])).coeff n : ℤ) : ℚ) := by
  rw [oddProductSeries, PowerSeries.coeff_mk]
  exact congrArg (fun z : ℤ => (z : ℚ)) (by
    simpa only [pow_one] using (coeff_prod_range_pow_stable hN 1).symm)

/-- Taking any natural power commutes with the stabilized finite-product coefficients. -/
theorem coeff_oddProductSeries_pow_eq {n N : ℕ} (hN : n ≤ N) (k : ℕ) :
    PowerSeries.coeff n (oddProductSeries ^ k) =
      ((((∏ j ∈ range N, (1 + X ^ (2 * j + 1) : ℤ[X])) ^ k).coeff n : ℤ) : ℚ) := by
  let q : ℚ[X] := (∏ j ∈ range N, (1 + X ^ (2 * j + 1) : ℤ[X])).map
    (Int.castRingHom ℚ)
  have hcoeff : ∀ i, i ≤ n → PowerSeries.coeff i oddProductSeries =
      PowerSeries.coeff i (q : PowerSeries ℚ) := by
    intro i hi
    rw [coeff_oddProductSeries_eq (hi.trans hN), Polynomial.coeff_coe]
    simp [q]
  rw [coeff_pow_eq_of_coeff_eq hcoeff k]
  rw [← Polynomial.coe_pow, Polynomial.coeff_coe]
  change (((∏ j ∈ range N, (1 + X ^ (2 * j + 1) : ℤ[X])).map
    (Int.castRingHom ℚ)) ^ k).coeff n = _
  rw [← Polynomial.map_pow, Polynomial.coeff_map]
  rfl

/-- The constant coefficient of the genuine formal odd-factor product is one. -/
theorem constantCoeff_oddProductSeries : PowerSeries.constantCoeff oddProductSeries = 1 := by
  simpa only [← PowerSeries.coeff_zero_eq_constantCoeff] using
    (show PowerSeries.coeff 0 oddProductSeries = 1 by simp [oddProductSeries])

/-- The coefficient used in the original definition is the coefficient of a power of
one fixed formal power series, including at degree zero. -/
theorem coeff_oddProductSeries_pow_coeffProd (n : ℕ) :
    PowerSeries.coeff n (oddProductSeries ^ (24 * n)) = (coeffProd n : ℚ) := by
  simpa only [coeffProd] using coeff_oddProductSeries_pow_eq (n := n) le_rfl (24 * n)

end Candidates.A005148Cloitre
