import Sorry.Enumerative.CraigPunClaims

/-!
Degree-two Jensen hyperbolicity versus weak neighbour log-concavity.

Source conventions: Craig–Pun https://arxiv.org/abs/1911.05264v4,
main.tex lines 821 (weak LC), 825–827 (Jensen), 839 (all roots real), and
851 (regular counts, k ≥ 2). The actual finite counts are imported unchanged.
No source-conjecture or infinite-tail admission is used by these proofs.

`hyperbolic_quadratic_iff` proves, for a ≠ 0 over ℝ, that all complex zeros
of aX²+bX+c are real iff b²−4ac ≥ 0. The forward direction constructs a
complex root using algebraic closure and uses its realness; the reverse
uses the real square root of a nonnegative discriminant. Equality permits
repeated roots. The nonzero leading hypothesis cannot be dropped for the
zero polynomial. `jensen_two` keeps the essential binomial middle factor 2.
Positivity of the actual count at n+2 supplies that nonzero leading term,
so for k ≥ 2, hyperbolicity at SHIFT n is equivalent to weak LC at CENTER
n+1, including shift zero. Counts are cast through ℝ/ℤ without truncating
signed expressions. This pays only the quadratic bridge: Euler count
identities, cubic discriminants, global tails and leastness remain separate
obligations, not consequences of the examples or this pointwise equivalence.
-/

set_option autoImplicit false

namespace Sorry.Enumerative.JensenQuadraticBridge

open Polynomial
open Sorry.Enumerative.CraigPunClaims

#check IsAlgClosed.exists_pow_nat_eq
#check exists_quadratic_eq_zero
#check quadratic_eq_zero_iff
#check discrim_eq_sq_of_quadratic_eq_zero
#check Real.mul_self_sqrt
#check Complex.ofReal_ne_zero

/-- A genuine real quadratic is hyperbolic exactly when its discriminant is
nonnegative. Equality is allowed: double roots are not excluded. -/
theorem hyperbolic_quadratic_iff (a b c : ℝ) (ha : a ≠ 0) :
    Hyperbolic (C a * X ^ 2 + C b * X + C c) ↔ 0 ≤ b ^ 2 - 4 * a * c := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  constructor
  · intro h
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (discrim (a : ℂ) (b : ℂ) (c : ℂ))
      (show 0 < (2 : ℕ) by decide)
    obtain ⟨z, hz⟩ := exists_quadratic_eq_zero haC ⟨s, by simpa [sq] using hs.symm⟩
    have hzEval : aeval z (C a * X ^ 2 + C b * X + C c) = 0 := by
      simpa [sq] using hz
    have him := h z hzEval
    have hr : a * (z.re * z.re) + b * z.re + c = 0 := by
      have := congrArg Complex.re hz
      simpa [Complex.mul_re, him] using this
    rw [← discrim, discrim_eq_sq_of_quadratic_eq_zero hr]
    exact sq_nonneg _
  · intro hd z hz
    have hz' : (a : ℂ) * (z * z) + (b : ℂ) * z + (c : ℂ) = 0 := by
      simpa [sq] using hz
    have hs : discrim (a : ℂ) (b : ℂ) (c : ℂ) =
        (Real.sqrt (b ^ 2 - 4 * a * c) : ℂ) * (Real.sqrt (b ^ 2 - 4 * a * c) : ℂ) := by
      dsimp [discrim]
      exact_mod_cast (Real.mul_self_sqrt hd).symm
    rcases (quadratic_eq_zero_iff haC hs z).mp hz' with h | h
    · rw [h]
      simp [Complex.div_im]
    · rw [h]
      simp [Complex.div_im]

/-- Exact expansion of the binomially weighted Jensen definition.
The coefficient of X is twice the middle count, not the middle count. -/
theorem jensen_two (a : ℕ → ℕ) (n : ℕ) :
    jensen a 2 n = C (a (n + 2) : ℝ) * X ^ 2 +
      C (2 * (a (n + 1) : ℝ)) * X + C (a n : ℝ) := by
  norm_num [jensen, Finset.sum_range_succ]
  simp only [Polynomial.C_ofNat]
  ring

/-- On the actual k-regular partition count, degree-two Jensen hyperbolicity
at SHIFT n is precisely WEAK log-concavity at CENTER n+1, including n=0.
Positivity of the count supplies a nonzero quadratic coefficient. -/
theorem kregular_jensen_two_iff_weakLogConcaveAt (k n : ℕ) (hk : 2 ≤ k) :
    Hyperbolic (jensen (kRegularCount k) 2 n) ↔
      WeakLogConcaveAt (kRegularCount k) (n + 1) := by
  have ha : (kRegularCount k (n + 2) : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (kRegularCount_pos k (n + 2) hk))
  rw [jensen_two, hyperbolic_quadratic_iff _ _ _ ha, weakLogConcaveAt_shift]
  constructor
  · intro hd
    have hr : (kRegularCount k n : ℝ) * (kRegularCount k (n + 2) : ℝ) ≤
        (kRegularCount k (n + 1) : ℝ) ^ 2 := by nlinarith
    exact_mod_cast hr
  · intro hc
    have hr : (kRegularCount k n : ℝ) * (kRegularCount k (n + 2) : ℝ) ≤
        (kRegularCount k (n + 1) : ℝ) ^ 2 := by exact_mod_cast hc
    nlinarith

#print axioms hyperbolic_quadratic_iff
#print axioms jensen_two
#print axioms kregular_jensen_two_iff_weakLogConcaveAt
#check kregular_jensen_two_iff_weakLogConcaveAt

end Sorry.Enumerative.JensenQuadraticBridge
