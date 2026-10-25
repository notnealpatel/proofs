/-
Reproducible ROUND3 semantic smoke tests, separate from source fidelity,
experiments, and proofs of conjectures. All examples are admission-free.
Compile after generating CraigPunClaims.olean as recorded in Round3Review.md.
-/
import Sorry.Mining.Enumerative.CraigPunClaims

set_option autoImplicit false

namespace Mining.Enumerative.CraigPunChecks
open Mining.Enumerative.CraigPunClaims Polynomial

example : ¬ Hyperbolic (0 : Polynomial ℝ) := by
  intro h
  have hi := h Complex.I (by simp)
  norm_num at hi

example : ¬ Hyperbolic (X ^ 2 + 1 : Polynomial ℝ) := by
  intro h
  have hi := h Complex.I (by norm_num [Complex.I_sq])
  norm_num at hi

example : Hyperbolic ((X - C 1) ^ 2 : Polynomial ℝ) := by
  intro z hz
  have hz' : (z - 1) ^ 2 = 0 := by simpa using hz
  have hz1 : z = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hz')
  simp [hz1]

example : Hyperbolic (C 1 : Polynomial ℝ) := by
  intro z hz
  norm_num at hz

example : JensenCutoffTable 2 2 32 ∧ JensenCutoffTable 3 2 57 ∧
    JensenCutoffTable 4 2 16 ∧ JensenCutoffTable 5 2 41 ∧
    JensenCutoffTable 2 3 120 ∧ JensenCutoffTable 3 3 184 ∧
    JensenCutoffTable 4 3 63 ∧ JensenCutoffTable 5 3 136 ∧
    JensenCutoffTable 2 4 266 ∧ JensenCutoffTable 3 4 390 ∧
    JensenCutoffTable 4 4 137 ∧ JensenCutoffTable 5 4 294 := by
  norm_num [JensenCutoffTable]

#print Mining.Enumerative.CraigPunClaims.recovered_dongJi_order_d
#print Mining.Enumerative.CraigPunClaims.recovered_dongJi_all_minima
#print Mining.Enumerative.CraigPunClaims.cutoff_ratio_possible_convergence_candidate
#print Mining.Enumerative.CraigPunClaims.IsLeastJensenCutoff
#print Mining.Enumerative.CraigPunClaims.Hyperbolic

end Mining.Enumerative.CraigPunChecks
