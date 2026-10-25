import Sorry.Enumerative.CraigPunClaims

/-!
Craig–Pun semantic checks for hyperbolicity and cutoff-table transcription.

These examples reject the zero polynomial and X²+1, accept a repeated real
root and a nonzero constant, and check every one of the twelve table entries.
They use definitions/algebra, not the admitted Jensen tails. The diagnostic
commands expose recovered statements and conventions; table membership is
not a proof that a cutoff is valid or least on its infinite domain.
-/

set_option autoImplicit false

namespace Sorry.Enumerative.CraigPunChecks
open Sorry.Enumerative.CraigPunClaims Polynomial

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

#print Sorry.Enumerative.CraigPunClaims.recovered_dongJi_order_d
#print Sorry.Enumerative.CraigPunClaims.recovered_dongJi_all_minima
#print Sorry.Enumerative.CraigPunClaims.cutoff_ratio_possible_convergence_candidate
#print Sorry.Enumerative.CraigPunClaims.IsLeastJensenCutoff
#print Sorry.Enumerative.CraigPunClaims.Hyperbolic

end Sorry.Enumerative.CraigPunChecks
