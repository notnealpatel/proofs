import Sorry.Enumerative.A005148Cloitre
import Sorry.Enumerative.A005148Hypergeometric
import Sorry.Enumerative.A005148SquareRoot

set_option autoImplicit false

namespace Candidates.A005148ConvolutionReduction

open PowerSeries Finset
open Candidates.A005148Cloitre

/-- The generating series of the actual integer product coefficients, including constant one. -/
noncomputable def G : PowerSeries ℚ :=
  PowerSeries.mk fun n => (coeffProd n : ℚ)

/-- The series `G` uses the product coefficients, not the offset-zero OEIS sequence. -/
theorem coeff_G (n : ℕ) : coeff n G = (coeffProd n : ℚ) := by
  simp [G]

/-- The empty product and zeroth power give product coefficient one at zero. -/
theorem coeffProd_zero : coeffProd 0 = 1 := by
  simp [coeffProd]

example : coeff 0 G = 1 := by simp [coeff_G, coeffProd_zero]
example : coeff 1 G = 24 := by
  simp [coeff_G, coeffProd, Polynomial.coeff_one_add_X_pow]

/-- Both actual factors have constant coefficient one. -/
theorem constantCoeff_product :
    constantCoeff (A005148Hypergeometric.C * G) = 1 := by
  simp [G, A005148Hypergeometric.C, coeffProd_zero]

/-- The zero-degree product coefficient agrees with the literal square-root series. -/
theorem coeff_product_zero :
    coeff 0 (A005148Hypergeometric.C * G) = coeff 0 A005148SquareRoot.S := by
  simpa only [coeff_zero_eq_constantCoeff, A005148SquareRoot.constantCoeff_S]
    using constantCoeff_product

/-- Splitting off index zero leaves exactly the positive-index integer convolution. -/
theorem coeff_product (n : ℕ) :
    coeff n (A005148Hypergeometric.C * G) =
      (n.centralBinom : ℚ) ^ 3 +
        ((∑ i ∈ Icc 1 n, ((n - i).centralBinom : ℤ) ^ 3 * coeffProd i : ℤ) : ℚ) := by
  rw [mul_comm, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_G, A005148Hypergeometric.coeff_C,
    ← Nat.centralBinom_eq_two_mul_choose]
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  simp only [Nat.sub_zero, coeffProd_zero, Int.cast_one, one_mul,
    Nat.zero_add]
  congr 1
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- The original integer identity at a positive index is exactly coefficient equality. -/
theorem convolution_iff_coeff (n : ℕ) :
    (∑ i ∈ Icc 1 n, ((n - i).centralBinom : ℤ) ^ 3 * coeffProd i =
      shanksBeukersRhs n) ↔
    coeff n (A005148Hypergeometric.C * G) = coeff n A005148SquareRoot.S := by
  rw [coeff_product, A005148SquareRoot.coeff_S]
  have hcast :
      ((shanksBeukersRhs n : ℤ) : ℚ) =
        (n.centralBinom : ℚ) * (16 ^ n - (n.centralBinom : ℚ) ^ 2) := by
    simp [shanksBeukersRhs]
  constructor
  · intro h
    rw [h, hcast]
    ring
  · intro h
    apply Int.cast_injective (α := ℚ)
    rw [hcast]
    linear_combination h

/-- The full original Shanks–Beukers proposition is equivalent to the actual series product. -/
theorem convolution_iff_product :
    (∀ n : ℕ, 1 ≤ n →
      ∑ i ∈ Icc 1 n, ((n - i).centralBinom : ℤ) ^ 3 * coeffProd i =
        shanksBeukersRhs n) ↔
    A005148Hypergeometric.C * G = A005148SquareRoot.S := by
  constructor
  · intro h
    ext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact coeff_product_zero
    · exact (convolution_iff_coeff n).mp (h n hn)
  · intro h n hn
    exact (convolution_iff_coeff n).mpr (congrArg (coeff n) h)

/-- Constant one selects the positive normalized root, so product equality is quadratic equality. -/
theorem product_iff_quadratic :
    (A005148Hypergeometric.C * G = A005148SquareRoot.S) ↔
    (1 - PowerSeries.C (64 : ℚ) * X) * (A005148Hypergeometric.C * G) ^ 2 = 1 := by
  constructor
  · intro h
    rw [h]
    exact A005148SquareRoot.quadratic_identity
  · intro h
    exact A005148SquareRoot.eq_S_of_quadratic_identity _ constantCoeff_product h

/-- Exact reduction of the original full integer convolution to the unpaid quadratic identity. -/
theorem convolution_iff_quadratic :
    (∀ n : ℕ, 1 ≤ n →
      ∑ i ∈ Icc 1 n, ((n - i).centralBinom : ℤ) ^ 3 * coeffProd i =
        shanksBeukersRhs n) ↔
    (1 - PowerSeries.C (64 : ℚ) * X) * (A005148Hypergeometric.C * G) ^ 2 = 1 :=
  convolution_iff_product.trans product_iff_quadratic

example : constantCoeff (A005148Hypergeometric.C * G) = 1 :=
  constantCoeff_product

example : (1 : ℕ) ∈ Icc 1 1 ∧
    ∑ i ∈ Icc 1 1, ((1 - i).centralBinom : ℤ) ^ 3 * coeffProd i =
      shanksBeukersRhs 1 := by
  simp [coeffProd, shanksBeukersRhs, Polynomial.coeff_one_add_X_pow,
    Nat.centralBinom, Nat.choose]

end Candidates.A005148ConvolutionReduction
