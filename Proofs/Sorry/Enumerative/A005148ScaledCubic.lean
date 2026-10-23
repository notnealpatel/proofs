import Sorry.Enumerative.A005148Hypergeometric
import Mathlib.RingTheory.PowerSeries.Substitution

set_option autoImplicit false

namespace Candidates.A005148ScaledCubic

open PowerSeries

/-- The exact cubic central-binomial series evaluated at `X/16`. -/
noncomputable def H : PowerSeries ℚ :=
  Candidates.A005148Hypergeometric.C.subst (PowerSeries.C (1 / 16 : ℚ) * X)

/-- Substitution at `X/16` is coefficient rescaling of the original series. -/
theorem H_eq_rescale :
    H = rescale (1 / 16 : ℚ) Candidates.A005148Hypergeometric.C := by
  rw [rescale_eq_subst]
  simp [H, Algebra.smul_def]

/-- The coefficients are the original binomial cubes multiplied by `16⁻ⁿ`. -/
theorem coeff_H (n : ℕ) :
    coeff n H = (1 / 16 : ℚ) ^ n *
      coeff n Candidates.A005148Hypergeometric.C := by
  rw [H_eq_rescale, coeff_rescale]

example : coeff 0 H = 1 := by
  norm_num [coeff_H]

/-- The scaled binomial cubes satisfy the recurrence with ratio `(2n+1)³/2`. -/
theorem recurrence (n : ℕ) :
    (n + 1 : ℚ) ^ 3 * coeff (n + 1) H =
      (1 / 2 : ℚ) * (2 * n + 1 : ℚ) ^ 3 * coeff n H := by
  rw [coeff_H, coeff_H, pow_succ]
  have h := Candidates.A005148Hypergeometric.cubic_recurrence n
  linear_combination (1 / 16 : ℚ) ^ n / 16 * h

/-- The scaled series satisfies the Euler form of its cubic differential equation. -/
theorem euler_equation :
    Candidates.A005148Hypergeometric.theta
        (Candidates.A005148Hypergeometric.theta
          (Candidates.A005148Hypergeometric.theta H)) =
      X * (PowerSeries.C 4 * Candidates.A005148Hypergeometric.theta
        (Candidates.A005148Hypergeometric.theta
          (Candidates.A005148Hypergeometric.theta H)) +
        PowerSeries.C 6 * Candidates.A005148Hypergeometric.theta
          (Candidates.A005148Hypergeometric.theta H) +
        PowerSeries.C 3 * Candidates.A005148Hypergeometric.theta H + PowerSeries.C (1 / 2 : ℚ) * H) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp only [Candidates.A005148Hypergeometric.coeff_theta, coeff_succ_X_mul,
      map_add, coeff_C_mul]
    have h := recurrence n
    push_cast
    linear_combination h

/-- The constant coefficient of the actual substituted series is one. -/
theorem coeff_zero_H : coeff 0 H = 1 := by
  norm_num [coeff_H]

/-- The actual substitution of the binomial-cube series satisfies the ordinary third-order
ODE required by the quadratic pullback bridge. -/
theorem differential_equation :
    X ^ 2 * (1 - 4 * X) * derivative ℚ (derivative ℚ (derivative ℚ H)) +
      (3 * X - 18 * X ^ 2) * derivative ℚ (derivative ℚ H) +
      (1 - 13 * X) * derivative ℚ H - PowerSeries.C (1 / 2 : ℚ) * H = 0 := by
  apply (mul_left_cancel₀ (X_ne_zero (R := ℚ)))
  calc
    X * (X ^ 2 * (1 - 4 * X) * derivative ℚ (derivative ℚ (derivative ℚ H)) +
        (3 * X - 18 * X ^ 2) * derivative ℚ (derivative ℚ H) +
        (1 - 13 * X) * derivative ℚ H - PowerSeries.C (1 / 2 : ℚ) * H) =
      X * derivative ℚ (X * derivative ℚ (X * derivative ℚ H)) -
        X * (4 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ H))) +
          6 * (X * derivative ℚ (X * derivative ℚ H)) +
          3 * (X * derivative ℚ H) + PowerSeries.C (1 / 2 : ℚ) * H) := by
      simp only [Derivation.leibniz, smul_eq_mul, map_add, derivative_X, mul_one]
      ring
    _ = X * 0 := by
      simpa only [Candidates.A005148Hypergeometric.theta, map_ofNat, sub_self, mul_zero] using
        sub_eq_zero.mpr euler_equation

example : coeff 0 H = 1 ∧
    X ^ 2 * (1 - 4 * X) * derivative ℚ (derivative ℚ (derivative ℚ H)) +
      (3 * X - 18 * X ^ 2) * derivative ℚ (derivative ℚ H) +
      (1 - 13 * X) * derivative ℚ H - PowerSeries.C (1 / 2 : ℚ) * H = 0 :=
  ⟨coeff_zero_H, differential_equation⟩

end Candidates.A005148ScaledCubic
