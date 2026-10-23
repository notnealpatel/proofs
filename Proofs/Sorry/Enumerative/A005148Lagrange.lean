import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic
set_option autoImplicit false
open PowerSeries
namespace A005148Lagrange
/-- The positive-degree residue cancellation for the inverse of a unit series.
This is the monomial step in formal change of variables. -/
theorem inverse_power_residue (U : PowerSeries ℚ) (_hU : constantCoeff U ≠ 0)
    (m : ℕ) (hm : 0 < m) :
    coeff m (U⁻¹ ^ m) + coeff (m - 1) (derivative ℚ U * U⁻¹ ^ (m + 1)) = 0 := by
  have hd : derivative ℚ (U⁻¹ ^ m) =
      -(m : PowerSeries ℚ) * (derivative ℚ U * U⁻¹ ^ (m + 1)) := by
    rw [derivative_pow, derivative_inv']
    have he : m - 1 + 2 = m + 1 := by omega
    calc
      _ = -(m : PowerSeries ℚ) * (derivative ℚ U *
          (U⁻¹ ^ (m - 1) * U⁻¹ ^ 2)) := by ring
      _ = _ := by rw [← pow_add, he]
  have hn : (m : PowerSeries ℚ) = C (m : ℚ) := by simp
  have hc := congrArg (coeff (m - 1)) hd
  have he : m - 1 + 1 = m := by omega
  rw [coeff_derivative, he, neg_mul, map_neg, hn, coeff_C_mul] at hc
  have heQ : ((m - 1 : ℕ) : ℚ) + 1 = (m : ℚ) := by exact_mod_cast he
  have hc' : coeff m (U⁻¹ ^ m) * (m : ℚ) =
      -(m : ℚ) * coeff (m - 1) (derivative ℚ U * U⁻¹ ^ (m + 1)) := by
    simpa only [heQ, neg_mul] using hc
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  apply (mul_eq_zero.mp ?_).resolve_left hm'
  nlinarith [hc']

/-- Unit powers cancel inside the finite residue calculation. -/
theorem power_mul_inverse_power (U : PowerSeries ℚ) (hU : constantCoeff U ≠ 0)
    (k m : ℕ) : U ^ k * U⁻¹ ^ (k + m) = U⁻¹ ^ m := by
  rw [pow_add, ← mul_assoc, ← mul_pow, PowerSeries.mul_inv_cancel U hU, one_pow, one_mul]

/-- Change of variables for one monomial under `w = X * U`.
Only its matching degree contributes to the transformed coefficient. -/
theorem monomial_change_variable (U : PowerSeries ℚ) (hU : constantCoeff U ≠ 0)
    (n k : ℕ) :
    coeff n ((X * U) ^ k * derivative ℚ (X * U) * U⁻¹ ^ (n + 1)) =
      if k = n then 1 else 0 := by
  have hfactor : (X * U) ^ k * derivative ℚ (X * U) * U⁻¹ ^ (n + 1) =
      X ^ k * (U ^ k * U⁻¹ ^ (n + 1) * (U + X * derivative ℚ U)) := by
    rw [mul_pow, Derivation.leibniz, derivative_X]
    ring
  rw [hfactor, coeff_X_pow_mul']
  by_cases hkn : k ≤ n
  · rw [if_pos hkn]
    have he : n + 1 = k + (n - k + 1) := by omega
    rw [he, power_mul_inverse_power U hU]
    have hexpand : U⁻¹ ^ (n - k + 1) * (U + X * derivative ℚ U) =
        U⁻¹ ^ (n - k) + X * (derivative ℚ U * U⁻¹ ^ (n - k + 1)) := by
      rw [pow_succ]
      have hcancel := PowerSeries.inv_mul_cancel U hU
      calc
        _ = U⁻¹ ^ (n - k) * (U⁻¹ * U) +
            X * (derivative ℚ U * (U⁻¹ ^ (n - k) * U⁻¹)) := by ring
        _ = _ := by rw [hcancel, mul_one]
    rw [hexpand, map_add]
    by_cases heq : k = n
    · subst k
      simp
    · rw [if_neg heq]
      have hm : 0 < n - k := by omega
      have hx : coeff (n - k) (X * (derivative ℚ U * U⁻¹ ^ (n - k + 1))) =
          coeff (n - k - 1) (derivative ℚ U * U⁻¹ ^ (n - k + 1)) := by
        simpa only [pow_one, if_pos (by omega : 1 ≤ n - k)] using
          coeff_X_pow_mul' (derivative ℚ U * U⁻¹ ^ (n - k + 1)) 1 (n - k)
      rw [hx]
      exact inverse_power_residue U hU (n - k) hm
  · rw [if_neg hkn, if_neg (by omega : k ≠ n)]

/-- Substitution by `X * U`, followed by multiplication, has a finite coefficient expansion. -/
theorem coeff_subst_mul (f U A : PowerSeries ℚ) (n : ℕ) :
    coeff n (f.subst (X * U) * A) =
      ∑ k ∈ Finset.range (n + 1), coeff k f * coeff n ((X * U) ^ k * A) := by
  have hs : HasSubst (X * U) := HasSubst.of_constantCoeff_zero' (by simp)
  have hc (i : ℕ) (hi : i ≤ n) :
      coeff i (f.subst (X * U)) =
        ∑ k ∈ Finset.range (n + 1), coeff k f * coeff i ((X * U) ^ k) := by
    rw [coeff_subst' hs]
    apply finsum_eq_sum_of_support_subset
    intro k hk
    apply Finset.mem_range.mpr
    by_contra hkn
    have hik : ¬ k ≤ i := by omega
    have hz : coeff i ((X * U) ^ k) = 0 := by
      rw [mul_pow, coeff_X_pow_mul', if_neg hik]
    exact hk (by simp [hz])
  rw [coeff_mul]
  have hexp : (∑ p ∈ Finset.antidiagonal n,
      coeff p.1 (f.subst (X * U)) * coeff p.2 A) =
      ∑ p ∈ Finset.antidiagonal n, ∑ k ∈ Finset.range (n + 1),
        (coeff k f * coeff p.1 ((X * U) ^ k)) * coeff p.2 A := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [hc p.1 (by have hh := Finset.mem_antidiagonal.mp hp; omega), Finset.sum_mul]
  rw [hexp, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [coeff_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  ring

/-- Formal coefficient change of variables for any power series under `w = X * U`. -/
theorem coeff_change_variable (f U : PowerSeries ℚ) (hU : constantCoeff U ≠ 0)
    (n : ℕ) :
    coeff n (f.subst (X * U) * derivative ℚ (X * U) * U⁻¹ ^ (n + 1)) = coeff n f := by
  rw [mul_assoc, coeff_subst_mul]
  simp_rw [← mul_assoc, monomial_change_variable U hU n]
  simp

/-- The diagonal Lagrange identity: the diagonal coefficients of `Phi^n`
form the series `G` satisfying `w * G = X * w'`, where `w = X * Phi(w)`.
The inverse used in the proof is only that of the unit `Phi(w)`, never of `w`. -/
theorem diagonal_lagrange (Phi w : PowerSeries ℚ)
    (hPhi : constantCoeff Phi = 1) (hw0 : constantCoeff w = 0)
    (hw : w = X * Phi.subst w) :
    w * mk (fun n ↦ coeff n (Phi ^ n)) = X * derivative ℚ w := by
  let U : PowerSeries ℚ := Phi.subst w
  have hwU : w = X * U := hw
  have hs : HasSubst w := HasSubst.of_constantCoeff_zero' hw0
  have hU : constantCoeff U = 1 := by
    rw [← coeff_zero_eq_constantCoeff]
    change coeff 0 (Phi.subst w) = 1
    rw [hwU, ← mul_one (Phi.subst (X * U)), coeff_subst_mul]
    simp [hPhi]
  have hUne : constantCoeff U ≠ 0 := by rw [hU]; exact one_ne_zero
  have hG : mk (fun n ↦ coeff n (Phi ^ n)) = derivative ℚ w * U⁻¹ := by
    ext n
    rw [coeff_mk]
    have hc := coeff_change_variable (Phi ^ n) U hUne n
    rw [← hwU, subst_pow hs] at hc
    change coeff n (U ^ n * derivative ℚ w * U⁻¹ ^ (n + 1)) = coeff n (Phi ^ n) at hc
    have he : U ^ n * derivative ℚ w * U⁻¹ ^ (n + 1) = derivative ℚ w * U⁻¹ := by
      calc
        _ = derivative ℚ w * (U ^ n * U⁻¹ ^ (n + 1)) := by ring
        _ = _ := by rw [power_mul_inverse_power U hUne n 1, pow_one]
    rw [he] at hc
    exact hc.symm
  rw [hG, hwU]
  calc
    _ = X * derivative ℚ (X * U) * (U * U⁻¹) := by ring
    _ = _ := by rw [PowerSeries.mul_inv_cancel U hUne, mul_one]

example : constantCoeff (1 : PowerSeries ℚ) = 1 ∧
    constantCoeff (X : PowerSeries ℚ) = 0 ∧
    (X : PowerSeries ℚ) = X * (1 : PowerSeries ℚ).subst X := by simp

example : (X : PowerSeries ℚ) * mk (fun n ↦ coeff n ((1 : PowerSeries ℚ) ^ n)) =
    X * derivative ℚ (X : PowerSeries ℚ) :=
  diagonal_lagrange 1 X (by simp) (by simp) (by simp)

example : constantCoeff (1 : PowerSeries ℚ) ≠ 0 := by simp
example : coeff 1 ((1 : PowerSeries ℚ)⁻¹ ^ 1) +
    coeff 0 (derivative ℚ (1 : PowerSeries ℚ) * (1 : PowerSeries ℚ)⁻¹ ^ 2) = 0 := by
  simp
end A005148Lagrange
