import Sorry.Enumerative.A005148EllipticSeries
import Sorry.Enumerative.A005148SymmetricSquare
import Sorry.Enumerative.A005148ScaledCubic
import Sorry.Enumerative.A005148Pullback
import Sorry.Enumerative.A005148ClausenUnique

set_option autoImplicit false

namespace Candidates.A005148Clausen

open PowerSeries

/-- The square of the concrete elliptic series solves the common Clausen equation. -/
theorem elliptic_square_ode :
    A005148ClausenUnique.L (A005148EllipticSeries.F ^ 2) = 0 := by
  have hF :
      X * (1 - X) * derivative ℚ (derivative ℚ A005148EllipticSeries.F) +
        (1 - 2 * X) * derivative ℚ A005148EllipticSeries.F -
        (1 / 4 : ℚ) • A005148EllipticSeries.F = 0 := by
    simpa only [Algebra.smul_def, algebraMap_eq] using A005148EllipticSeries.elliptic_ode
  simpa only [A005148ClausenUnique.L, A005148ClausenUnique.u,
    A005148ClausenUnique.s, Algebra.smul_def, algebraMap_eq, mul_assoc] using
    A005148SymmetricSquare.symmetric_square A005148EllipticSeries.F hF

/-- The actual scaled binomial-cube series, pulled back quadratically, solves the same ODE. -/
theorem cubic_pullback_ode :
    A005148ClausenUnique.L (A005148ScaledCubic.H.subst A005148Pullback.u) = 0 := by
  simpa only [A005148ClausenUnique.L, A005148ClausenUnique.u,
    A005148ClausenUnique.s, A005148Pullback.u, A005148Pullback.s] using
    A005148Pullback.ode_pullback A005148ScaledCubic.H
      A005148ScaledCubic.differential_equation

/-- Quadratic substitution preserves the constant coefficient because its argument vanishes
at the origin. -/
theorem coeff_zero_subst_u (f : PowerSeries ℚ) :
    coeff 0 (f.subst A005148Pullback.u) = coeff 0 f := by
  rw [coeff_zero_eq_constantCoeff]
  change MvPowerSeries.constantCoeff (f.subst A005148Pullback.u) = constantCoeff f
  rw [constantCoeff_subst A005148Pullback.hasSubst_u]
  rw [finsum_eq_single _ 0]
  · simp
  · intro n hn
    have hu : MvPowerSeries.constantCoeff A005148Pullback.u = 0 :=
      A005148Pullback.constantCoeff_u
    simp [map_pow, hu, hn]

/-- Uniqueness identifies the elliptic square with the quadratic pullback of the actual
scaled binomial-cube series. Both constant coefficients are one. -/
theorem square_eq_scaled_pullback :
    A005148EllipticSeries.F ^ 2 =
      A005148ScaledCubic.H.subst A005148Pullback.u := by
  apply A005148ClausenUnique.unique _ _ elliptic_square_ode cubic_pullback_ode
  rw [coeff_zero_subst_u, coeff_zero_eq_constantCoeff, map_pow,
    ← coeff_zero_eq_constantCoeff, A005148EllipticSeries.coeff_zero_F,
    A005148ScaledCubic.coeff_zero_H, one_pow]

/-- Legal associativity of the two substitutions combines the scaling and quadratic
argument into the original Clausen argument. -/
theorem scaled_pullback_eq :
    A005148ScaledCubic.H.subst A005148Pullback.u =
      A005148Hypergeometric.C.subst
        (PowerSeries.C (1 / 16 : ℚ) * (X * (1 - X))) := by
  have ha : HasSubst (PowerSeries.C (1 / 16 : ℚ) * (X : PowerSeries ℚ)) :=
    HasSubst.X'.mul_right
  have hassoc :
      PowerSeries.subst A005148Pullback.u
        (A005148Hypergeometric.C.subst (PowerSeries.C (1 / 16 : ℚ) * X)) =
        A005148Hypergeometric.C.subst
          (PowerSeries.subst A005148Pullback.u (PowerSeries.C (1 / 16 : ℚ) * X)) := by
    simpa only [PowerSeries.subst_def] using
      MvPowerSeries.subst_comp_subst_apply ha.const A005148Pullback.hasSubst_u.const
        A005148Hypergeometric.C
  unfold A005148ScaledCubic.H
  rw [hassoc, subst_mul A005148Pullback.hasSubst_u, subst_C,
    subst_X A005148Pullback.hasSubst_u]
  rfl

/-- Formal Clausen identity over rational power series: the square of the series with
coefficients `binom(2n,n)^2 / 16^n` is the binomial-cube series substituted at
`X(1-X)/16`. This is not the Shanks–Beukers convolution identity. -/
theorem clausen :
    A005148EllipticSeries.F ^ 2 =
      A005148Hypergeometric.C.subst
        (PowerSeries.C (1 / 16 : ℚ) * (X * (1 - X))) := by
  exact square_eq_scaled_pullback.trans scaled_pullback_eq

example : Nonempty (PowerSeries ℚ) := ⟨0⟩

example : A005148ClausenUnique.L (A005148EllipticSeries.F ^ 2) = 0 ∧
    A005148ClausenUnique.L (A005148ScaledCubic.H.subst A005148Pullback.u) = 0 ∧
    coeff 0 (A005148EllipticSeries.F ^ 2) =
      coeff 0 (A005148ScaledCubic.H.subst A005148Pullback.u) := by
  refine ⟨elliptic_square_ode, cubic_pullback_ode, ?_⟩
  rw [coeff_zero_subst_u, coeff_zero_eq_constantCoeff, map_pow,
    ← coeff_zero_eq_constantCoeff, A005148EllipticSeries.coeff_zero_F,
    A005148ScaledCubic.coeff_zero_H, one_pow]

end Candidates.A005148Clausen
