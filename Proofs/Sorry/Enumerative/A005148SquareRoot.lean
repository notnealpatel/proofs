import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic

set_option autoImplicit false

namespace Candidates.A005148SquareRoot

open PowerSeries

/-- The literal central-binomial series with coefficient `centralBinom n * 16^n`. -/
noncomputable def S : PowerSeries ℚ :=
  PowerSeries.mk fun n => (n.centralBinom : ℚ) * 16 ^ n

/-- Coefficients of the literal central-binomial series. -/
theorem coeff_S (n : ℕ) : coeff n S = (n.centralBinom : ℚ) * 16 ^ n := by
  simp [S]

example : coeff 0 S = 1 := by norm_num [coeff_S, Nat.centralBinom]
example : coeff 1 S = 32 := by norm_num [coeff_S, Nat.centralBinom, Nat.choose]
example : coeff 2 S = 1536 := by norm_num [coeff_S, Nat.centralBinom, Nat.choose]

/-- The literal series is normalized to constant coefficient one. -/
theorem constantCoeff_S : constantCoeff S = 1 := by
  norm_num [S, Nat.centralBinom]

/-- The actual central-binomial coefficients give the first-order coefficient recurrence. -/
theorem coeff_recurrence (n : ℕ) :
    ((n : ℚ) + 1) * coeff (n + 1) S =
      (64 * (n : ℚ) + 32) * coeff n S := by
  have h : ((n : ℚ) + 1) * ((n + 1).centralBinom : ℚ) =
      2 * (2 * (n : ℚ) + 1) * (n.centralBinom : ℚ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  rw [coeff_S, coeff_S, pow_succ]
  linear_combination 16 * (16 : ℚ) ^ n * h

/-- The concrete series satisfies `(1 - 64 X) S' = 32 S`. -/
theorem differential_equation :
    (1 - C (64 : ℚ) * X) * derivative ℚ S = C (32 : ℚ) * S := by
  rw [sub_mul, one_mul, mul_assoc]
  ext n
  cases n with
  | zero =>
    simp only [map_sub, coeff_C_mul, coeff_zero_X_mul, mul_zero, sub_zero,
      coeff_derivative]
    norm_num [coeff_S, Nat.centralBinom, Nat.choose]
  | succ n =>
    simp only [map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_derivative]
    have h := coeff_recurrence (n + 1)
    push_cast at h ⊢
    linear_combination h

/-- The quadratic expression has zero derivative by the concrete first-order equation. -/
theorem derivative_quadratic :
    derivative ℚ ((1 - C (64 : ℚ) * X) * S ^ 2) = 0 := by
  simp only [Derivation.leibniz, map_sub, derivative_one, derivative_C,
    derivative_X, zero_sub, derivative_pow]
  have h := differential_equation
  have h32 : C (32 : ℚ) = (32 : PowerSeries ℚ) := by norm_cast
  have h64 : C (64 : ℚ) = (64 : PowerSeries ℚ) := by norm_cast
  rw [h32, h64] at h
  rw [h64]
  norm_num
  linear_combination 2 * S * h

/-- The literal central-binomial series is the normalized inverse square root of `1 - 64 X`. -/
theorem quadratic_identity : (1 - C (64 : ℚ) * X) * S ^ 2 = 1 := by
  apply PowerSeries.derivative.ext
  · simpa only [derivative_one] using derivative_quadratic
  · simp [constantCoeff_S]

/-- Constant coefficient one selects the unique solution of the quadratic identity. -/
theorem eq_S_of_quadratic_identity (f : PowerSeries ℚ)
    (h0 : constantCoeff f = 1)
    (hf : (1 - C (64 : ℚ) * X) * f ^ 2 = 1) : f = S := by
  have hfactor : (1 - C (64 : ℚ) * X : PowerSeries ℚ) ≠ 0 := by
    intro h
    have hc := congrArg constantCoeff h
    norm_num at hc
  have hsquare : f ^ 2 = S ^ 2 :=
    mul_left_cancel₀ hfactor (hf.trans quadratic_identity.symm)
  rcases (Commute.all f S).sq_eq_sq_iff_eq_or_eq_neg.mp hsquare with heq | hneg
  · exact heq
  · have hc := congrArg constantCoeff hneg
    rw [h0, map_neg, constantCoeff_S] at hc
    norm_num at hc

example : constantCoeff S = 1 ∧ (1 - C (64 : ℚ) * X) * S ^ 2 = 1 :=
  ⟨constantCoeff_S, quadratic_identity⟩

end Candidates.A005148SquareRoot
