import Sorry.Enumerative.A005148ProductLagrange
import Sorry.Enumerative.A005148ProductLambert
import Sorry.Enumerative.A005148ConvolutionReduction

set_option autoImplicit false

namespace Candidates.A005148ModularConsumer

open PowerSeries Candidates.A005148Cloitre

/-- The actual modular argument: `X` times the twenty-fourth power of the
inverse of the stabilized odd product, with its constant unit fixed to one. -/
noncomputable def T : PowerSeries ℚ :=
  X * (invOfUnit oddProductSeries 1) ^ 24

example : constantCoeff T = 0 := by simp [T]
example : coeff 1 T = 1 := by
  unfold T
  rw [coeff_succ_X_mul]
  simp

/-- The actual modular argument has zero constant coefficient. -/
theorem constantCoeff_T : constantCoeff T = 0 := by simp [T]

/-- The specified inverse, not a free inverse-series assumption, cancels the
actual odd product to give `T * P^24 = X`. -/
theorem T_mul_oddProduct_pow : T * oddProductSeries ^ 24 = X := by
  have hinv : invOfUnit oddProductSeries 1 * oddProductSeries = 1 :=
    invOfUnit_mul _ _ (by simpa using constantCoeff_oddProductSeries)
  calc
    T * oddProductSeries ^ 24 =
        X * (invOfUnit oddProductSeries 1 * oddProductSeries) ^ 24 := by
      unfold T
      rw [mul_pow]
      ring
    _ = X := by rw [hinv]; simp

private theorem oddProduct_subst_ne_zero (w : PowerSeries ℚ)
    (hs : HasSubst w) : PowerSeries.subst w oddProductSeries ≠ 0 := by
  have hu : IsUnit oddProductSeries :=
    isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_oddProductSeries]; exact isUnit_one)
  simpa only [coe_substAlgHom] using (hu.map (substAlgHom hs)).ne_zero

/-- Composing the actual modular argument with any zero-constant Lagrange
inverse for `P^24` returns `X`. -/
theorem T_subst_lagrange (w : PowerSeries ℚ) (hw0 : constantCoeff w = 0)
    (hw : w = X * PowerSeries.subst w (oddProductSeries ^ 24)) :
    PowerSeries.subst w T = X := by
  have hs := HasSubst.of_constantCoeff_zero' hw0
  have hp := oddProduct_subst_ne_zero w hs
  have ht := congrArg (substAlgHom hs) T_mul_oddProduct_pow
  simp only [map_mul, map_pow, substAlgHom_X, coe_substAlgHom] at ht
  have hw' : w = X * (PowerSeries.subst w oddProductSeries) ^ 24 := by
    simpa only [subst_pow hs] using hw
  apply mul_right_cancel₀ (pow_ne_zero 24 hp)
  exact ht.trans hw'

/-- The Lambert identity and differentiated Lagrange equation imply the exact
reciprocal relation `(1 - 24 L(w)) G = 1` for every normalized actual inverse. -/
theorem lambert_subst_mul_G (w : PowerSeries ℚ)
    (hw0 : constantCoeff w = 0) (hw1 : coeff 1 w = 1)
    (hw : w = X * PowerSeries.subst w (oddProductSeries ^ 24))
    (hG : w * A005148ConvolutionReduction.G = X * derivative ℚ w) :
    PowerSeries.subst w (1 - C (24 : ℚ) * oddLambertSeries) *
      A005148ConvolutionReduction.G = 1 := by
  have hs := HasSubst.of_constantCoeff_zero' hw0
  let p := PowerSeries.subst w oddProductSeries
  let d := PowerSeries.subst w (derivative ℚ oddProductSeries)
  let a := PowerSeries.subst w (1 - C (24 : ℚ) * oddLambertSeries)
  let v := derivative ℚ w
  have hp : p ≠ 0 := oddProduct_subst_ne_zero w hs
  have hw' : w = X * p ^ 24 := by
    simpa only [subst_pow hs] using hw
  have hdiff : v = p ^ 24 + X * (24 * p ^ 23 * d * v) := by
    have he := congrArg (derivative ℚ) hw
    rw [Derivation.leibniz, derivative_X, derivative_subst hs, derivative_pow] at he
    simp only [smul_eq_mul, ← coe_substAlgHom hs, map_mul, map_pow,
      map_natCast] at he
    norm_num at he
    simpa only [p, d, v, coe_substAlgHom, mul_comm, add_comm] using he
  have hlam : p * PowerSeries.subst w oddLambertSeries = w * d := by
    have he := congrArg (substAlgHom hs) oddProductSeries_mul_oddLambertSeries
    simpa only [map_mul, substAlgHom_X, coe_substAlgHom] using he
  have hpa : p * a = p - 24 * w * d := by
    have ha : a = 1 - 24 * PowerSeries.subst w oddLambertSeries := by
      dsimp [a]
      have h24 : C (24 : ℚ) = (24 : PowerSeries ℚ) := map_natCast C 24
      rw [h24]
      simp only [← coe_substAlgHom hs, map_sub, map_mul, map_one, map_ofNat]
    rw [ha]
    calc
      p * (1 - 24 * PowerSeries.subst w oddLambertSeries) =
          p - 24 * (p * PowerSeries.subst w oddLambertSeries) := by ring
      _ = p - 24 * w * d := by rw [hlam]; ring
  have hpv : p * v = p ^ 25 + 24 * w * d * v := by
    calc
      p * v = p * (p ^ 24 + X * (24 * p ^ 23 * d * v)) :=
        congrArg (p * ·) hdiff
      _ = p ^ 25 + 24 * w * d * v := by rw [hw']; ring
  have hav : a * v = p ^ 24 := by
    apply mul_left_cancel₀ hp
    calc
      p * (a * v) = (p * a) * v := by ring
      _ = (p - 24 * w * d) * v := by rw [hpa]
      _ = p * v - 24 * w * d * v := by ring
      _ = p * p ^ 24 := by rw [hpv]; ring
  have hwne : w ≠ 0 := by
    intro hz
    have he := hw1
    rw [hz, map_zero] at he
    exact zero_ne_one he
  apply mul_left_cancel₀ hwne
  change w * (a * A005148ConvolutionReduction.G) = w * 1
  calc
    w * (a * A005148ConvolutionReduction.G) =
        a * (w * A005148ConvolutionReduction.G) := by ring
    _ = a * (X * v) := by rw [hG]
    _ = X * (a * v) := by ring
    _ = X * p ^ 24 := by rw [hav]
    _ = w * 1 := by rw [← hw', mul_one]

/-- Conditional modular consumer for the actual odd product and Lambert series.
The sole unpaid premise is the displayed modular certificate; it implies the
original full integer convolution at every positive index. -/
theorem convolution_of_modular_certificate
    (hcert : (1 - C (24 : ℚ) * oddLambertSeries) ^ 2 =
      (1 - C (64 : ℚ) * T) *
        (PowerSeries.subst T A005148Hypergeometric.C) ^ 2) :
    ∀ n : ℕ, 1 ≤ n →
      ∑ i ∈ Finset.Icc 1 n, ((n - i).centralBinom : ℤ) ^ 3 * coeffProd i =
        shanksBeukersRhs n := by
  obtain ⟨w, hw0, hw1, hw, hG⟩ := exists_oddProduct_lagrange
  have hs := HasSubst.of_constantCoeff_zero' hw0
  have hts := HasSubst.of_constantCoeff_zero' constantCoeff_T
  have htw := T_subst_lagrange w hw0 hw
  have hag := lambert_subst_mul_G w hw0 hw1 hw hG
  let a := PowerSeries.subst w (1 - C (24 : ℚ) * oddLambertSeries)
  have hquad : a ^ 2 = (1 - C (64 : ℚ) * X) * A005148Hypergeometric.C ^ 2 := by
    have he := congrArg (substAlgHom hs) hcert
    simp only [map_pow, map_mul, map_sub, map_one, coe_substAlgHom] at he
    rw [subst_comp_subst_apply hts hs, htw, X_subst] at he
    have h64 : PowerSeries.subst w (C (64 : ℚ)) = C (64 : ℚ) := by
      exact subst_C (64 : ℚ)
    change (PowerSeries.subst w (1 - C (24 : ℚ) * oddLambertSeries)) ^ 2 = _
    rw [subst_sub hs, subst_mul hs]
    have hone : PowerSeries.subst w (1 : PowerSeries ℚ) = 1 := by
      simpa only [coe_substAlgHom] using (map_one (substAlgHom hs))
    rw [hone]
    simpa only [h64] using he
  apply A005148ConvolutionReduction.convolution_iff_quadratic.mpr
  calc
    (1 - C (64 : ℚ) * X) *
        (A005148Hypergeometric.C * A005148ConvolutionReduction.G) ^ 2 =
        ((1 - C (64 : ℚ) * X) * A005148Hypergeometric.C ^ 2) *
          A005148ConvolutionReduction.G ^ 2 := by ring
    _ = a ^ 2 * A005148ConvolutionReduction.G ^ 2 := by rw [hquad]
    _ = (a * A005148ConvolutionReduction.G) ^ 2 := by ring
    _ = 1 := by rw [hag]; simp

end Candidates.A005148ModularConsumer
