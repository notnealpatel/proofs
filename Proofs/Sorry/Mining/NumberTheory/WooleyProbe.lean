import Sorry.Mining.NumberTheory.WooleyClaims

set_option autoImplicit false

#check Nat.minFac
#check Nat.minFac_prime
#check Nat.minFac_le_of_dvd
#check Nat.le_self_pow
#check Nat.pow_le_pow_right
#check Nat.nth
#check Nat.prime_nth_prime
#check Nat.ceil
#check Real.log
#print Candidates.A137328Refutation.primorialFirst
#print WooleyClaims.generatedProduct
#print WooleyClaims.generatedPrime
#print WooleyClaims.reducedTowerMinusOne
#print WooleyClaims.smallestPrimeNotDividing
#print WooleyClaims.smallestPrimeAbove
#check WooleyClaims.superpowered_generator_in_prime_order
#check WooleyClaims.tower_leastFactor_is_smallest_absent
#check WooleyClaims.reduced_generator_in_prime_order
#check WooleyClaims.interval_primes_dvd_tower
#check WooleyClaims.factorial_tower_next_prime
#check WooleyClaims.factorial_refinement_next_prime

-- The literal source generator begins 2,3,5. Nothing beyond this tiny
-- prefix is evaluated: huge tower terms are not a sensible direct algorithm.
example : WooleyClaims.generatedPrime WooleyClaims.towerMinusOne 0 = 2 := rfl
example : WooleyClaims.generatedPrime WooleyClaims.towerMinusOne 1 = 3 := by
  norm_num [WooleyClaims.generatedPrime, WooleyClaims.generatedProduct,
    WooleyClaims.towerMinusOne]
example : WooleyClaims.leastDivisorOverOne 0 (Nat.minFac 0) := by
  simpa using WooleyClaims.minFac_is_leastDivisor 0 (by omega)
example : ¬ WooleyClaims.leastDivisorOverOne 1 (Nat.minFac 1) := by
  simp [WooleyClaims.leastDivisorOverOne]

-- Repeat the full transitive audit after importing the exact compiled module.
#print axioms WooleyClaims.generatedProduct_pos
#print axioms WooleyClaims.generatedProduct_eq_prod
#print axioms WooleyClaims.generatedPrime_zero
#print axioms WooleyClaims.towerMinusOne_gt_one
#print axioms WooleyClaims.towerLeastFactor_prime
#print axioms WooleyClaims.minFac_is_leastDivisor
#print axioms WooleyClaims.minFac_boundaries
#print axioms WooleyClaims.factorialRefinement_boundaries
#print axioms WooleyClaims.superpowered_generator_in_prime_order
#print axioms WooleyClaims.tower_leastFactor_is_smallest_absent
#print axioms WooleyClaims.reduced_generator_in_prime_order
#print axioms WooleyClaims.interval_primes_dvd_tower
#print axioms WooleyClaims.factorial_tower_next_prime
#print axioms WooleyClaims.factorial_refinement_next_prime
