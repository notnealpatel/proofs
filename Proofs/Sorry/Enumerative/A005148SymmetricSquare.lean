import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic

set_option autoImplicit false

namespace A005148SymmetricSquare

open PowerSeries

local notation "D" => PowerSeries.derivative ℚ
local notation "u" => ((X : PowerSeries ℚ) * (1 - X))
local notation "s" => (1 - 2 * (X : PowerSeries ℚ))

/-- A formal solution of the Legendre second-order equation has a square
satisfying the cleared symmetric-square third-order equation. All divisions
are rational scalar actions, not division by a power series. -/
theorem symmetric_square (F : PowerSeries ℚ)
    (hF : u * D (D F) + s * D F - (1 / 4 : ℚ) • F = 0) :
    u ^ 2 * D (D (D (F ^ 2))) + 3 * u * s * D (D (F ^ 2)) +
      (1 - 7 * u) * D (F ^ 2) - (1 / 2 : ℚ) • (s * F ^ 2) = 0 := by
  have htwo : D (2 : PowerSeries ℚ) = 0 := by
    simpa using (Derivation.map_natCast (PowerSeries.derivative ℚ) 2)
  have hDF : D (u * D (D F) + s * D F - (1 / 4 : ℚ) • F) = 0 := by
    rw [hF, map_zero]
  calc
    _ = (2 * u * F) * D (u * D (D F) + s * D F - (1 / 4 : ℚ) • F) +
        (6 * u * D F + 2 * s * F) *
          (u * D (D F) + s * D F - (1 / 4 : ℚ) • F) := by
      simp only [pow_two, map_sub, map_add, Derivation.leibniz,
        Derivation.map_smul, smul_eq_mul, derivative_X,
        Derivation.map_one_eq_zero, htwo]
      algebra
    _ = 0 := by rw [hDF, hF, mul_zero, mul_zero, add_zero]

example : u * D (D (0 : PowerSeries ℚ)) + s * D 0 -
    (1 / 4 : ℚ) • (0 : PowerSeries ℚ) = 0 := by simp

end A005148SymmetricSquare
