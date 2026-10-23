import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic

set_option autoImplicit false

namespace Candidates.A005148ClausenUnique

open PowerSeries

/-- The polynomial `X(1-X)` in rational formal power series. -/
noncomputable def u : PowerSeries ℚ := X * (1 - X)

/-- The polynomial `1-2X` in rational formal power series. -/
noncomputable def s : PowerSeries ℚ := 1 - 2 * X

/-- The cleared Clausen operator `u²Y''' + 3usY'' + (1-7u)Y' - sY/2`.
The final division is multiplication by the rational scalar `1/2`. -/
noncomputable def L (Y : PowerSeries ℚ) : PowerSeries ℚ :=
  u ^ 2 * derivative ℚ (derivative ℚ (derivative ℚ Y)) +
  3 * u * s * derivative ℚ (derivative ℚ Y) +
  (1 - 7 * u) * derivative ℚ Y - C (1 / 2 : ℚ) * s * Y

example : coeff 1 u = 1 := by simp [u]
example : coeff 0 s = 1 := by simp [s]
example : L 0 = 0 := by simp [L]

private theorem L_expand (Y : PowerSeries ℚ) :
    L Y = derivative ℚ Y - C (1 / 2 : ℚ) * Y +
      X * (C (3 : ℚ) * derivative ℚ (derivative ℚ Y) - C (7 : ℚ) * derivative ℚ Y + Y) +
      X * (X * (derivative ℚ (derivative ℚ (derivative ℚ Y)) -
        C (9 : ℚ) * derivative ℚ (derivative ℚ Y) + C (7 : ℚ) * derivative ℚ Y)) +
      X * (X * (X * (C (-2 : ℚ) * derivative ℚ (derivative ℚ (derivative ℚ Y)) +
        C (6 : ℚ) * derivative ℚ (derivative ℚ Y)))) +
      X * (X * (X * (X * derivative ℚ (derivative ℚ (derivative ℚ Y))))) := by
  unfold L u s
  simp only [map_ofNat, map_neg]
  have h : (2 : PowerSeries ℚ) * C (1 / 2 : ℚ) = 1 := by
    have hq : (2 : ℚ) * (1 / 2) = 1 := by norm_num
    simpa only [map_mul, map_ofNat, map_one] using congrArg (C : ℚ →+* PowerSeries ℚ) hq
  linear_combination (X * Y) * h

/-- The constant coefficient of the Clausen operator is `a₁-a₀/2`. -/
theorem coeff_zero_L (Y : PowerSeries ℚ) :
    coeff 0 (L Y) = coeff 1 Y - coeff 0 Y / 2 := by
  rw [L_expand]
  simp only [map_add, map_sub, coeff_zero_X_mul, coeff_C_mul, coeff_derivative,
    Nat.cast_zero, zero_add, add_zero, mul_one]
  ring

/-- Above the four boundary degrees, expansion of the operator gives the corrected recurrence. -/
theorem coeff_add_four_L (Y : PowerSeries ℚ) (k : ℕ) :
    coeff (k + 4) (L Y) =
      ((k : ℚ) + 5) ^ 3 * coeff (k + 5) Y -
      ((2 * ((k : ℚ) + 4) + 1) *
        (2 * ((k : ℚ) + 4) ^ 2 + 2 * ((k : ℚ) + 4) + 1) / 2) * coeff (k + 4) Y +
      ((k : ℚ) + 4) ^ 3 * coeff (k + 3) Y := by
  rw [L_expand]
  simp only [map_add, map_sub, map_neg, neg_mul, coeff_C_mul, coeff_succ_X_mul,
    show k + 4 = (k + 3) + 1 from rfl,
    show k + 3 = (k + 2) + 1 from rfl,
    show k + 2 = (k + 1) + 1 from rfl,
    coeff_derivative]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  ring

/-- In every positive degree the Clausen coefficient is a three-term expression.
Writing the degree as `n+1` avoids any truncated natural subtraction. -/
theorem coeff_succ_L (Y : PowerSeries ℚ) (n : ℕ) :
    coeff (n + 1) (L Y) =
      ((n : ℚ) + 2) ^ 3 * coeff (n + 2) Y -
      ((2 * ((n : ℚ) + 1) + 1) *
        (2 * ((n : ℚ) + 1) ^ 2 + 2 * ((n : ℚ) + 1) + 1) / 2) * coeff (n + 1) Y +
      ((n : ℚ) + 1) ^ 3 * coeff n Y := by
  by_cases hn : n < 3
  · interval_cases n <;> rw [L_expand] <;>
      simp only [map_add, map_sub, map_neg, neg_mul, coeff_C_mul, coeff_succ_X_mul,
        coeff_zero_X_mul, coeff_derivative, Nat.cast_ofNat] <;> norm_num <;> ring
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    convert coeff_add_four_L Y k using 1
    push_cast
    ring

/-- A solution has first coefficient one half its constant coefficient; this is the
`n=0` recurrence, with no predecessor coefficient. -/
theorem recurrence_zero (Y : PowerSeries ℚ) (hY : L Y = 0) :
    coeff 1 Y = coeff 0 Y / 2 := by
  have hc := congrArg (coeff 0) hY
  rw [coeff_zero_L, map_zero] at hc
  linarith

/-- The recurrence derived from the differential equation in degree `n+1`.
Equivalently, in degree `m ≥ 1` its predecessor coefficient is multiplied by `m³`.
In particular, the `+7X²Y'` term has not been omitted. -/
theorem recurrence_succ (Y : PowerSeries ℚ) (hY : L Y = 0) (n : ℕ) :
    ((n : ℚ) + 2) ^ 3 * coeff (n + 2) Y =
      ((2 * ((n : ℚ) + 1) + 1) *
        (2 * ((n : ℚ) + 1) ^ 2 + 2 * ((n : ℚ) + 1) + 1) / 2) * coeff (n + 1) Y -
      ((n : ℚ) + 1) ^ 3 * coeff n Y := by
  have hc := congrArg (coeff (n + 1)) hY
  rw [coeff_succ_L, map_zero] at hc
  linear_combination hc

/-- For a positive index `n`, a solution satisfies
`(n+1)³ a_(n+1) = ((2n+1)(2n²+2n+1)/2) a_n - n³ a_(n-1)`.
The positivity guard makes the natural predecessor genuine; degree zero is `recurrence_zero`. -/
theorem recurrence_pos (Y : PowerSeries ℚ) (hY : L Y = 0) (n : ℕ) (hn : 0 < n) :
    ((n : ℚ) + 1) ^ 3 * coeff (n + 1) Y =
      ((2 * (n : ℚ) + 1) * (2 * (n : ℚ) ^ 2 + 2 * (n : ℚ) + 1) / 2) * coeff n Y -
      (n : ℚ) ^ 3 * coeff (n - 1) Y := by
  cases n with
  | zero => omega
  | succ k =>
    convert recurrence_succ Y hY k using 1
    all_goals push_cast
    all_goals ring

/-- Two rational formal solutions of the cleared Clausen equation with the same
constant coefficient are equal. The singular origin requires only this one initial value. -/
theorem unique (f g : PowerSeries ℚ) (hf : L f = 0) (hg : L g = 0)
    (h0 : coeff 0 f = coeff 0 g) : f = g := by
  apply PowerSeries.ext
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => exact h0
    | succ m =>
      cases m with
      | zero =>
        rw [recurrence_zero f hf, recurrence_zero g hg, h0]
      | succ n =>
        have hfn := recurrence_succ f hf n
        have hgn := recurrence_succ g hg n
        rw [ih (n + 1) (by omega), ih n (by omega)] at hfn
        have hn : ((n : ℚ) + 2) ^ 3 ≠ 0 := by positivity
        exact mul_left_cancel₀ hn (hfn.trans hgn.symm)

example : L (0 : PowerSeries ℚ) = 0 ∧ L (0 : PowerSeries ℚ) = 0 ∧
    coeff 0 (0 : PowerSeries ℚ) = coeff 0 (0 : PowerSeries ℚ) := by
  simp [L]

example : L (X : PowerSeries ℚ) =
    1 - C (15 / 2 : ℚ) * X + C (8 : ℚ) * X ^ 2 := by
  simp only [L, u, s, derivative_X, derivative_one, map_zero, mul_zero, zero_add]
  have hhalf : C (1 / 2 : ℚ) + C (1 / 2 : ℚ) = (1 : PowerSeries ℚ) := by
    rw [← map_add]
    norm_num
  have h15 : C (15 / 2 : ℚ) = 7 + C (1 / 2 : ℚ) := by
    rw [← map_ofNat (C : ℚ →+* PowerSeries ℚ) 7, ← map_add]
    norm_num
  simp only [h15, map_ofNat]
  linear_combination X ^ 2 * hhalf

example : Nonempty (PowerSeries ℚ) := ⟨0⟩
example : Nonempty ℕ := ⟨0⟩

end Candidates.A005148ClausenUnique
