import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic

set_option autoImplicit false

namespace Candidates.A005148EllipticSeries

open PowerSeries

/-- The elliptic hypergeometric series with literal central-binomial coefficients. -/
noncomputable def F : PowerSeries ℚ :=
  PowerSeries.mk fun n => (Nat.choose (2 * n) n : ℚ) ^ 2 / 16 ^ n

/-- The coefficients of `F` are the squared central binomial coefficients divided by `16^n`. -/
theorem coeff_F (n : ℕ) : coeff n F = (Nat.choose (2 * n) n : ℚ) ^ 2 / 16 ^ n := by
  simp [F]

example : coeff 0 F = 1 := by norm_num [coeff_F]
example : coeff 1 F = 1 / 4 := by norm_num [coeff_F, Nat.choose]
example : coeff 2 F = 9 / 64 := by norm_num [coeff_F, Nat.choose]

/-- The constant coefficient of the elliptic series is one. -/
theorem coeff_zero_F : coeff 0 F = 1 := by norm_num [coeff_F]

/-- The actual binomial coefficients satisfy the first-order ratio identity, over `ℚ`. -/
theorem central_binomial_ratio (n : ℕ) :
    ((n : ℚ) + 1) * (Nat.choose (2 * (n + 1)) (n + 1) : ℚ) =
      2 * (2 * (n : ℚ) + 1) * (Nat.choose (2 * n) n : ℚ) := by
  exact_mod_cast Nat.succ_mul_centralBinom_succ n

/-- The concrete elliptic coefficients satisfy their hypergeometric recurrence. -/
theorem coeff_recurrence (n : ℕ) :
    ((n : ℚ) + 1) ^ 2 * coeff (n + 1) F =
      ((n : ℚ) + 1 / 2) ^ 2 * coeff n F := by
  rw [coeff_F, coeff_F]
  have h := congrArg (fun x : ℚ => x ^ 2) (central_binomial_ratio n)
  have hp : (16 : ℚ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hp]
  rw [pow_succ]
  linear_combination 4 * (16 : ℚ) ^ n * h

/-- The concrete elliptic series satisfies the hypergeometric differential equation.
The final term is multiplication by the constant series `1/4`, i.e. `F/4`. -/
theorem elliptic_ode :
    X * (1 - X) * derivative ℚ (derivative ℚ F) +
      (1 - 2 * X) * derivative ℚ F - C (1 / 4 : ℚ) * F = 0 := by
  have hEuler (g : PowerSeries ℚ) (n : ℕ) :
      coeff n (X * derivative ℚ g) = (n : ℚ) * coeff n g := by
    cases n with
    | zero => simp
    | succ n => simp only [coeff_succ_X_mul, coeff_derivative, Nat.cast_add,
        Nat.cast_one]; ring
  have htwo : (2 : PowerSeries ℚ) = C (2 : ℚ) := by norm_cast
  have hform :
      X * derivative ℚ (derivative ℚ F) + derivative ℚ F =
        X * (X * derivative ℚ (derivative ℚ F) + 2 * derivative ℚ F) +
          C (1 / 4 : ℚ) * F := by
    ext n
    cases n with
    | zero =>
      simp only [map_add, coeff_zero_X_mul, zero_add, coeff_derivative, coeff_C_mul]
      norm_num [coeff_F, Nat.choose]
    | succ n =>
      simp only [map_add, coeff_succ_X_mul, hEuler, coeff_derivative, coeff_C_mul]
      rw [htwo, coeff_C_mul]
      simp only [coeff_derivative]
      push_cast
      have hrec := coeff_recurrence (n + 1)
      push_cast at hrec
      linear_combination hrec
  linear_combination hform

end Candidates.A005148EllipticSeries
