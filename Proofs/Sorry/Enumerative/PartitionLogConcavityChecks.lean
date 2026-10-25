import Sorry.Enumerative.HeimNeuhauserClaims
import Sorry.Enumerative.JensenQuadraticBridge

/-!
Partition log-concavity boundary and quadratic-bridge checks.

`ordinary_logConcave_tail` exposes Roy's historical n > 25 statement from
the separately admitted correct ordinary exception classification. It is
not an independent proof, and must not be changed to the false n ≥ 25
endpoint. The remaining examples check repeated-root allowance, negative
leading coefficients, binomial weighting, nonzero actual leading count,
and the shift-zero/center-one convention without using source-tail claims.
-/

set_option autoImplicit false

namespace Sorry.Enumerative.PartitionLogConcavityChecks

open Polynomial CraigPunClaims HeimNeuhauserClaims JensenQuadraticBridge

/-- Exact recovered Roy H1 tail: positive center n>25. Checked projection of
separately admitted correct ordinary classification, not an independent proof. -/
theorem ordinary_logConcave_tail (n : ℕ) (hn : 25 < n) :
    WeakLogConcaveAt p n :=
  ordinary_minimal_center_cutoff.1 n (by omega)

#print axioms ordinary_logConcave_tail
#print ordinary_logConcave_tail

-- Equality in the discriminant is allowed: a repeated real root.
example : Hyperbolic (C 1 * X ^ 2 + C 2 * X + C 1 : Polynomial ℝ) := by
  apply (hyperbolic_quadratic_iff 1 2 1 (by norm_num)).mpr
  norm_num

example : ¬ Hyperbolic (C 1 * X ^ 2 + C 0 * X + C 1 : Polynomial ℝ) := by
  rw [hyperbolic_quadratic_iff 1 0 1 (by norm_num)]
  norm_num

example : Hyperbolic (C (-1) * X ^ 2 + C 0 * X + C 1 : Polynomial ℝ) := by
  apply (hyperbolic_quadratic_iff (-1) 0 1 (by norm_num)).mpr
  norm_num

example : Hyperbolic (jensen (fun _ => 1) 2 0) := by
  rw [jensen_two]
  have h : Hyperbolic (C 1 * X ^ 2 + C 2 * X + C 1 : Polynomial ℝ) := by
    apply (hyperbolic_quadratic_iff 1 2 1 (by norm_num)).mpr
    norm_num
  simpa using h

example : (jensen (kRegularCount 2) 2 0).coeff 2 ≠ 0 :=
  ne_of_gt (kregular_jensen_coeff_top_pos 2 2 0 (by decide))

example : Hyperbolic (jensen (kRegularCount 2) 2 0) ↔
    (kRegularCount 2 0 : ℤ) * (kRegularCount 2 2 : ℤ) ≤ (kRegularCount 2 1 : ℤ) ^ 2 := by
  simpa only [weakLogConcaveAt_shift, Nat.zero_add] using
    (kregular_jensen_two_iff_weakLogConcaveAt 2 0 (by decide))

end Sorry.Enumerative.PartitionLogConcavityChecks
