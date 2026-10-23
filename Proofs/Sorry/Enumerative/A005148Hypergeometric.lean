import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic

set_option autoImplicit false

namespace Candidates.A005148Hypergeometric

open PowerSeries

/-- The generating series of the cubes of the exact central binomial coefficients. -/
noncomputable def C : PowerSeries ℚ :=
  PowerSeries.mk (fun n => (Nat.choose (2 * n) n : ℚ) ^ 3)

/-- The Euler differential operator `X d/dX` on rational formal power series. -/
noncomputable def theta (f : PowerSeries ℚ) : PowerSeries ℚ :=
  X * PowerSeries.derivative ℚ f

/-- Coefficients of the cubic central-binomial series are the specified binomial cubes. -/
@[simp] theorem coeff_C (n : ℕ) :
    coeff n C = (Nat.choose (2 * n) n : ℚ) ^ 3 := by
  simp [C]

example : coeff 0 C = 1 := by norm_num
example : coeff 1 C = 8 := by norm_num [Nat.choose]

/-- The Euler operator multiplies the coefficient of degree `n` by `n`. -/
@[simp] theorem coeff_theta (f : PowerSeries ℚ) (n : ℕ) :
    coeff n (theta f) = (n : ℚ) * coeff n f := by
  cases n with
  | zero => simp [theta]
  | succ n => simp [theta, coeff_succ_X_mul, coeff_derivative, mul_comm]

example : theta (1 : PowerSeries ℚ) = 0 := by
  ext n
  simp

/-- The exact binomial cubes satisfy the hypergeometric coefficient recurrence. -/
theorem cubic_recurrence (n : ℕ) :
    (n + 1 : ℚ) ^ 3 * coeff (n + 1) C =
      8 * (2 * n + 1 : ℚ) ^ 3 * coeff n C := by
  have h : (n + 1 : ℚ) * (Nat.centralBinom (n + 1) : ℚ) =
      2 * (2 * n + 1 : ℚ) * (Nat.centralBinom n : ℚ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  simp only [coeff_C, ← Nat.centralBinom_eq_two_mul_choose]
  calc
    _ = ((n + 1 : ℚ) * (Nat.centralBinom (n + 1) : ℚ)) ^ 3 := by ring
    _ = (2 * (2 * n + 1 : ℚ) * (Nat.centralBinom n : ℚ)) ^ 3 := by rw [h]
    _ = _ := by ring

/-- The cubic central-binomial series satisfies its third-order hypergeometric equation. -/
theorem differential_equation :
    theta (theta (theta C)) =
      PowerSeries.C 8 * (X * (PowerSeries.C 8 * theta (theta (theta C)) +
        PowerSeries.C 12 * theta (theta C) + PowerSeries.C 6 * theta C + C)) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp only [coeff_theta, coeff_C_mul, coeff_succ_X_mul, map_add]
    have h := cubic_recurrence n
    push_cast
    linear_combination h

/-- Every solution of the same differential equation satisfies its coefficient recurrence. -/
theorem recurrence_of_differential_equation (f : PowerSeries ℚ)
    (hf : theta (theta (theta f)) =
      PowerSeries.C 8 * (X * (PowerSeries.C 8 * theta (theta (theta f)) +
        PowerSeries.C 12 * theta (theta f) + PowerSeries.C 6 * theta f + f))) (n : ℕ) :
    (n + 1 : ℚ) ^ 3 * coeff (n + 1) f =
      8 * (2 * n + 1 : ℚ) ^ 3 * coeff n f := by
  have h := congrArg (coeff (n + 1)) hf
  simp only [coeff_theta, coeff_C_mul, coeff_succ_X_mul, map_add] at h
  push_cast at h
  linear_combination h

/-- A solution with constant coefficient one is the exact cubic central-binomial series. -/
theorem eq_C_of_differential_equation (f : PowerSeries ℚ) (h0 : coeff 0 f = 1)
    (hf : theta (theta (theta f)) =
      PowerSeries.C 8 * (X * (PowerSeries.C 8 * theta (theta (theta f)) +
        PowerSeries.C 12 * theta (theta f) + PowerSeries.C 6 * theta f + f))) :
    f = C := by
  ext n
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    have hrec := recurrence_of_differential_equation f hf n
    rw [ih, ← cubic_recurrence n] at hrec
    have hn : (n + 1 : ℚ) ^ 3 ≠ 0 := by positivity
    exact (mul_left_cancel₀ hn hrec)

example : coeff 0 C = 1 ∧
    theta (theta (theta C)) =
      PowerSeries.C 8 * (X * (PowerSeries.C 8 * theta (theta (theta C)) +
        PowerSeries.C 12 * theta (theta C) + PowerSeries.C 6 * theta C + C)) :=
  ⟨by norm_num, differential_equation⟩

end Candidates.A005148Hypergeometric
