import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Candidates.A005148SquaredODEUnique

open PowerSeries

/-- The Euler derivation on rational formal power series. -/
noncomputable def euler (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.X * PowerSeries.derivative ℚ f

example : euler (X : PowerSeries ℚ) = X := by simp [euler]
example : euler (1 : PowerSeries ℚ) = 0 := by simp [euler]

private theorem coeff_euler (f : PowerSeries ℚ) (n : ℕ) :
    coeff n (euler f) = (n : ℚ) * coeff n f := by
  cases n with
  | zero => simp [euler, coeff_zero_eq_constantCoeff]
  | succ n => rw [euler, coeff_succ_X_mul, coeff_derivative]; push_cast; ring

private theorem coeff_mul_next (f g : PowerSeries ℚ) (n : ℕ)
    (hf : ∀ k < n, coeff k f = 0) (hg : constantCoeff g = 0) :
    coeff (n + 1) (f * g) = coeff n f * coeff 1 g := by
  rw [coeff_mul]
  apply Finset.sum_eq_single (n, 1)
  · intro p hp hne
    have hp' : p.1 + p.2 = n + 1 := Finset.mem_antidiagonal.mp hp
    by_cases hlt : p.1 < n
    · rw [hf p.1 hlt, zero_mul]
    · have hz : p.2 = 0 := by
        by_contra hnz
        have heq : p = (n, 1) := by ext <;> omega
        exact hne heq
      simp [hz, coeff_zero_eq_constantCoeff, hg]
  · intro hnot
    exact False.elim (hnot (Finset.mem_antidiagonal.mpr (by omega)))

/-- Two normalized solutions of the same squared Euler equation with nonzero
linear coefficient coincide. This proves uniqueness, not existence of either solution. -/
theorem squared_euler_unique (A U V : PowerSeries ℚ) (c u : ℚ)
    (hA : constantCoeff A = 1)
    (hU0 : constantCoeff U = 0) (hV0 : constantCoeff V = 0)
    (hU1 : coeff 1 U = u) (hV1 : coeff 1 V = u) (hu : u ≠ 0)
    (hU : (euler U)^2 = A^2 * U^2 * (1 + C c * U))
    (hV : (euler V)^2 = A^2 * V^2 * (1 + C c * V)) : U = V := by
  let W := U - V
  let S := euler U + euler V
  let B := A^2 * (U + V + C c * (U^2 + U*V + V^2))
  have hW0 : coeff 0 W = 0 := by simp [W, coeff_zero_eq_constantCoeff, hU0, hV0]
  have hW1 : coeff 1 W = 0 := by simp [W, hU1, hV1]
  have hS0 : constantCoeff S = 0 := by simp [S, euler]
  have hS1 : coeff 1 S = 2*u := by
    simp only [S, map_add, coeff_euler, hU1, hV1, Nat.cast_one, one_mul]
    ring
  have hB0 : constantCoeff B = 0 := by simp [B, hU0, hV0]
  have hB1 : coeff 1 B = 2*u := by
    simp only [B, pow_two, coeff_one_mul, map_mul, map_add, hA, hU0, hV0,
      hU1, hV1, constantCoeff_C]
    ring
  have hfactor : euler W * S = W * B := by
    have heW : euler W = euler U - euler V := by simp [euler, W, mul_sub]
    calc
      euler W * S = (euler U)^2 - (euler V)^2 := by rw [heW]; dsimp [S]; ring
      _ = A^2 * U^2 * (1 + C c * U) - A^2 * V^2 * (1 + C c * V) := by rw [hU, hV]
      _ = W * B := by dsimp [W, B]; ring
  have hzero : ∀ n, coeff n W = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn0 : n = 0
      · simpa [hn0] using hW0
      by_cases hn1 : n = 1
      · simpa [hn1] using hW1
      have helow : ∀ k < n, coeff k (euler W) = 0 := by
        intro k hk
        rw [coeff_euler, ih k hk, mul_zero]
      have heq := congrArg (coeff (n+1)) hfactor
      rw [coeff_mul_next (euler W) S n helow hS0,
        coeff_mul_next W B n ih hB0, coeff_euler, hS1, hB1] at heq
      have hnq : (n : ℚ) ≠ 1 := by exact_mod_cast (show n ≠ 1 from hn1)
      have hcancel : (n : ℚ) * coeff n W = coeff n W := by
        exact mul_right_cancel₀ (mul_ne_zero (by norm_num : (2 : ℚ) ≠ 0) hu) heq
      have hz : ((n : ℚ) - 1) * coeff n W = 0 := by
        calc
          ((n : ℚ) - 1) * coeff n W = (n : ℚ) * coeff n W - coeff n W := by ring
          _ = 0 := by rw [hcancel, sub_self]
      exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hnq)
  apply sub_eq_zero.mp
  apply PowerSeries.ext
  intro n
  simpa [W] using hzero n

example :
    constantCoeff (1 : PowerSeries ℚ) = 1 ∧
    constantCoeff (X : PowerSeries ℚ) = 0 ∧
    constantCoeff (X : PowerSeries ℚ) = 0 ∧
    coeff 1 (X : PowerSeries ℚ) = 1 ∧
    coeff 1 (X : PowerSeries ℚ) = 1 ∧ (1 : ℚ) ≠ 0 ∧
    (euler (X : PowerSeries ℚ))^2 =
      (1 : PowerSeries ℚ)^2 * X^2 * (1 + C (0 : ℚ) * X) ∧
    (euler (X : PowerSeries ℚ))^2 =
      (1 : PowerSeries ℚ)^2 * X^2 * (1 + C (0 : ℚ) * X) := by
  simp [euler]

end Candidates.A005148SquaredODEUnique
