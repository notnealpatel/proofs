import Sorry.Enumerative.A005148Cloitre

set_option autoImplicit false

namespace Candidates.A005148Integrality

open Polynomial Finset

/-- For positive `k` and `n`, differentiation gives an explicit integer quotient
of the degree-`n` coefficient of `Q^(k*n)` by `k`, with no conditions on `Q`. -/
theorem coeff_pow_mul_eq (Q : ℤ[X]) (k n : ℕ) (_hk : 0 < k) (hn : 0 < n) :
    (Q ^ (k * n)).coeff n =
      (k : ℤ) * (Q ^ (k * n - 1) * derivative Q).coeff (n - 1) := by
  have hnz : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have hder := congrArg (fun P : ℤ[X] => P.coeff (n - 1))
    (derivative_pow Q (k * n))
  rw [coeff_derivative, Nat.sub_add_cancel hn, mul_assoc, coeff_C_mul] at hder
  have hcast : ((n - 1 : ℕ) : ℤ) + 1 = (n : ℤ) := by
    exact_mod_cast Nat.sub_add_cancel hn
  rw [hcast] at hder
  push_cast at hder
  apply mul_right_cancel₀ hnz
  calc
    (Q ^ (k * n)).coeff n * (n : ℤ) =
        ((k : ℤ) * n) * (Q ^ (k * n - 1) * derivative Q).coeff (n - 1) := hder
    _ = ((k : ℤ) * (Q ^ (k * n - 1) * derivative Q).coeff (n - 1)) * n := by ring

/-- For every integer polynomial and every natural `k`, the degree-`n`
coefficient of `Q^(k*n)` is divisible by `k` whenever `n` is positive.
When `k = 0`, this is the positive-degree coefficient of `1`, namely zero. -/
theorem dvd_coeff_pow_mul (Q : ℤ[X]) (k n : ℕ) (hn : 0 < n) :
    (k : ℤ) ∣ (Q ^ (k * n)).coeff n := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [coeff_one, hn.ne']
  · exact ⟨(Q ^ (k * n - 1) * derivative Q).coeff (n - 1),
      coeff_pow_mul_eq Q k n hk hn⟩

example : (0 : ℕ) < 2 ∧ (0 : ℕ) < 1 := by decide
example : (2 : ℤ) ∣ (((1 + X : ℤ[X]) ^ (2 * 1)).coeff 1) :=
  dvd_coeff_pow_mul (1 + X) 2 1 (by decide)
example : (0 : ℤ) ∣ (((0 : ℤ[X]) ^ (0 * 1)).coeff 1) :=
  dvd_coeff_pow_mul 0 0 1 (by decide)

/-- The original finite-product coefficient is divisible by `24` in every
positive degree, independently of the Shanks–Beukers identity. -/
theorem twenty_four_dvd_coeffProd (n : ℕ) (hn : 0 < n) :
    (24 : ℤ) ∣ A005148Cloitre.coeffProd n := by
  exact dvd_coeff_pow_mul
    (∏ j ∈ range n, (1 + X ^ (2 * j + 1) : ℤ[X])) 24 n hn

/-- Every value of the original rational-valued A005148 sequence is an integer.
Its separately defined value at zero is handled without dividing `coeffProd 0`. -/
theorem a_integral (n : ℕ) : ∃ z : ℤ, A005148Cloitre.a n = (z : ℚ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, by simp [A005148Cloitre.a]⟩
  · obtain ⟨z, hz⟩ := twenty_four_dvd_coeffProd n hn
    refine ⟨z, ?_⟩
    rw [A005148Cloitre.a, if_neg hn.ne', hz]
    push_cast
    ring

example : A005148Cloitre.coeffProd 0 = 1 := by
  simp [A005148Cloitre.coeffProd]
example : A005148Cloitre.a 0 = (0 : ℤ) := by
  simp [A005148Cloitre.a]
example : ∃ z : ℤ, A005148Cloitre.a 1 = (z : ℚ) := a_integral 1

end Candidates.A005148Integrality
