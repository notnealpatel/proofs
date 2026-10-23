import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Inverse

set_option autoImplicit false

namespace A005148InverseSeries

open PowerSeries

/-- Every rational power series with constant term one admits a zero-constant-term
solution of `w = X * Phi(w)`; its linear coefficient is one. -/
theorem exists_inverse_series (Phi : PowerSeries ℚ)
    (hPhi : constantCoeff Phi = 1) :
    ∃ w : PowerSeries ℚ, constantCoeff w = 0 ∧
      w = X * Phi.subst w ∧ coeff 1 w = 1 := by
  let P : PowerSeries ℚ := X * Phi⁻¹
  have hP : constantCoeff P = 0 := by simp [P]
  have hP1 : coeff 1 P = 1 := by
    simp [P, coeff_succ_X_mul, hPhi]
  have hu : IsUnit (coeff 1 P) := hP1 ▸ isUnit_one
  let w := P.substInvOfIsUnit hu
  have hw : constantCoeff w = 0 := constantCoeff_substInvOfIsUnit P hu
  have hs : HasSubst w := HasSubst.of_constantCoeff_zero hw
  have hr : w * (Phi⁻¹).subst w = X := by
    have hr0 := subst_substInvOfIsUnit_right P hP hu
    change P.subst w = X at hr0
    dsimp only [P] at hr0
    rw [subst_mul hs, subst_X hs] at hr0
    exact hr0
  have hi : (Phi⁻¹).subst w * Phi.subst w = 1 := by
    rw [← subst_mul hs, PowerSeries.inv_mul_cancel Phi (by simp [hPhi]),
      ← coe_substAlgHom hs, map_one]
  have heq : w = X * Phi.subst w := by
    calc
      w = w * ((Phi⁻¹).subst w * Phi.subst w) := by rw [hi, mul_one]
      _ = X * Phi.subst w := by rw [← mul_assoc, hr]
  refine ⟨w, hw, heq, ?_⟩
  change coeff 1 (P.substInvOfIsUnit hu) = 1
  rw [coeff_one_substInvOfIsUnit, Units.val_inv_eq_inv_val, hu.unit_spec, hP1, inv_one]

set_option maxHeartbeats 800000 in
/-- Two zero-constant-term solutions of `w = X * Phi(w)` coincide.
No extra hypothesis on the linear coefficient is needed. -/
theorem inverse_series_unique (Phi : PowerSeries ℚ)
    (hPhi : constantCoeff Phi = 1) (u v : PowerSeries ℚ)
    (hu : constantCoeff u = 0) (hv : constantCoeff v = 0)
    (heu : u = X * Phi.subst u) (hev : v = X * Phi.subst v) : u = v := by
  let P : PowerSeries ℚ := X * Phi⁻¹
  have hP : constantCoeff P = 0 := by simp [P]
  have hP1 : coeff 1 P = 1 := by
    simp [P, coeff_succ_X_mul, hPhi]
  have hpunit : IsUnit (coeff 1 P) := hP1 ▸ isUnit_one
  generalize hQQ : P.substInvOfIsUnit hpunit = Q
  have hQ : Q.subst P = X := by
    rw [← hQQ]
    exact subst_substInvOfIsUnit_left P hP hpunit
  have hsolve (t : PowerSeries ℚ) (ht : constantCoeff t = 0)
      (het : t = X * Phi.subst t) : t = Q := by
    have hs : HasSubst t := HasSubst.of_constantCoeff_zero ht
    have hi : Phi.subst t * (Phi⁻¹).subst t = 1 := by
      rw [← subst_mul hs, PowerSeries.mul_inv_cancel Phi (by simp [hPhi]),
        ← coe_substAlgHom hs, map_one]
    have hr : P.subst t = X := by
      dsimp only [P]
      rw [subst_mul hs, subst_X hs]
      calc
        t * (Phi⁻¹).subst t = (X * Phi.subst t) * (Phi⁻¹).subst t := by
          exact congrArg (fun z : PowerSeries ℚ => z * (Phi⁻¹).subst t) het
        _ = X := by rw [mul_assoc, hi, mul_one]
    calc
      t = (X : PowerSeries ℚ).subst t := (subst_X hs).symm
      _ = PowerSeries.subst t (Q.subst P) := by rw [hQ]
      _ = Q.subst (P.subst t) :=
        subst_comp_subst_apply (R := ℚ) (S := ℚ) (T := ℚ) (a := P) (b := t)
          (HasSubst.of_constantCoeff_zero hP) hs Q
      _ = Q := by rw [hr, X_subst]
  exact (hsolve u hu heu).trans (hsolve v hv hev).symm

/-- In the constant input case `Phi = 1`, the solution is exactly `X`. -/
theorem inverse_series_one (w : PowerSeries ℚ) (hw0 : constantCoeff w = 0)
    (hw : w = X * (1 : PowerSeries ℚ).subst w) : w = X := by
  have hs : HasSubst w := HasSubst.of_constantCoeff_zero hw0
  simpa only [← coe_substAlgHom hs, map_one, mul_one] using hw

example : constantCoeff (1 : PowerSeries ℚ) = 1 ∧
    constantCoeff (X : PowerSeries ℚ) = 0 ∧
    (X : PowerSeries ℚ) = X * (1 : PowerSeries ℚ).subst X ∧
    coeff 1 (X : PowerSeries ℚ) = 1 := by
  simp

end A005148InverseSeries
