import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic

set_option autoImplicit false

namespace Candidates.A005148Pullback

open PowerSeries

local notation "D" => PowerSeries.derivative ℚ
local notation "x" => (PowerSeries.X : PowerSeries ℚ)

/-- The quadratic argument used to pull back the ordinary differential equation. -/
noncomputable def u : PowerSeries ℚ := x * (1 - x)

/-- The formal derivative of the quadratic argument. -/
noncomputable def s : PowerSeries ℚ := 1 - 2 * x

example : u = x - x ^ 2 := by unfold u; ring
example : s = 1 - 2 * x := rfl
example : constantCoeff u = 0 := by simp [u]
example : coeff 1 u = 1 := by
  have hu : u = x - x ^ 2 := by unfold u; ring
  simp [hu]

/-- The quadratic argument has zero constant coefficient, so formal substitution is legal. -/
theorem constantCoeff_u : constantCoeff u = 0 := by simp [u]

/-- Substitution at the quadratic argument is defined in the formal power series sense. -/
theorem hasSubst_u : HasSubst u := HasSubst.of_constantCoeff_zero constantCoeff_u

/-- The first derivative of the quadratic argument is its slope. -/
theorem derivative_u : D u = s := by
  simp only [u, s, Derivation.leibniz, map_sub, derivative_one, derivative_X]
  ring

/-- The slope has constant derivative minus two. -/
theorem derivative_s : D s = -2 := by
  have htwo : D (2 : PowerSeries ℚ) = 0 := Derivation.map_natCast (PowerSeries.derivative ℚ) 2
  simp [s, map_sub, Derivation.leibniz, htwo]

/-- The first formal chain rule at the quadratic argument. -/
theorem derivative_subst_u (H : PowerSeries ℚ) :
    D (H.subst u) = (D H).subst u * s := by
  rw [derivative_subst hasSubst_u, derivative_u]

/-- The second formal chain rule at the quadratic argument. -/
theorem derivative_two_subst_u (H : PowerSeries ℚ) :
    D (D (H.subst u)) = (D (D H)).subst u * s ^ 2 - 2 * (D H).subst u := by
  rw [derivative_subst_u, Derivation.leibniz, derivative_subst_u, derivative_s]
  ring

/-- The third formal chain rule at the quadratic argument. -/
theorem derivative_three_subst_u (H : PowerSeries ℚ) :
    D (D (D (H.subst u))) =
      (D (D (D H))).subst u * s ^ 3 - 6 * (D (D H)).subst u * s := by
  have htwo : D (2 : PowerSeries ℚ) = 0 := Derivation.map_natCast (PowerSeries.derivative ℚ) 2
  rw [derivative_two_subst_u, map_sub, Derivation.leibniz,
    derivative_subst_u, derivative_pow, derivative_s]
  simp only [htwo, Derivation.leibniz, derivative_subst_u]
  ring

/-- Pulling back the third-order operator multiplies the substituted original operator by
its slope. This identity holds for every rational formal power series, without an ODE premise. -/
theorem pullback_operator (H : PowerSeries ℚ) :
    u ^ 2 * D (D (D (H.subst u))) + 3 * u * s * D (D (H.subst u)) +
        (1 - 7 * u) * D (H.subst u) - C (1 / 2 : ℚ) * s * H.subst u =
      s * (x ^ 2 * (1 - 4 * x) * D (D (D H)) +
        (3 * x - 18 * x ^ 2) * D (D H) + (1 - 13 * x) * D H -
        C (1 / 2 : ℚ) * H).subst u := by
  rw [derivative_three_subst_u, derivative_two_subst_u, derivative_subst_u]
  simp only [← coe_substAlgHom hasSubst_u, map_sub, map_add, map_mul, map_pow,
    map_one, map_ofNat, substAlgHom_X]
  have hhalf : substAlgHom hasSubst_u (C (1 / 2 : ℚ)) = C (1 / 2 : ℚ) :=
    by simpa only [coe_substAlgHom, PowerSeries.C] using (subst_C (a := u) (1 / 2 : ℚ))
  rw [hhalf]
  unfold u s
  ring

/-- Every solution of the scaled binomial-cube ODE pulls back under `X * (1-X)` to
`u² Z''' + 3 u s Z'' + (1-7u) Z' - s Z/2 = 0`. No Clausen identity is assumed. -/
theorem ode_pullback (H : PowerSeries ℚ)
    (hH : x ^ 2 * (1 - 4 * x) * D (D (D H)) +
      (3 * x - 18 * x ^ 2) * D (D H) + (1 - 13 * x) * D H -
      C (1 / 2 : ℚ) * H = 0) :
    u ^ 2 * D (D (D (H.subst u))) + 3 * u * s * D (D (H.subst u)) +
      (1 - 7 * u) * D (H.subst u) - C (1 / 2 : ℚ) * s * H.subst u = 0 := by
  rw [pullback_operator, hH, ← coe_substAlgHom hasSubst_u, map_zero, mul_zero]

example : x ^ 2 * (1 - 4 * x) * D (D (D (0 : PowerSeries ℚ))) +
    (3 * x - 18 * x ^ 2) * D (D (0 : PowerSeries ℚ)) +
    (1 - 13 * x) * D (0 : PowerSeries ℚ) - C (1 / 2 : ℚ) * 0 = 0 := by simp

end Candidates.A005148Pullback
