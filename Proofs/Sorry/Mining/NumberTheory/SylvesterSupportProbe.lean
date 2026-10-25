import Sorry.Mining.NumberTheory.SylvesterSupport
set_option autoImplicit false

-- Focused compiler probes for every decisive API used by the bridge.
#check Nat.primeFactors_prod
#check Nat.prime_of_mem_primeFactors
#check Nat.dvd_of_mem_primeFactors
#check Nat.Coprime.disjoint_primeFactors
#check Nat.coprime_self_add_right
#check Nat.coprime_one_right
#check Finset.prod_union
#check Nat.prod_primeFactors_of_squarefree
#check Finset.prod_range_succ

namespace MullinSecondClaims

-- Meaning-bearing recurrences and the already-proved source recurrence bridge.
#print sylvester
#print sylvesterPrimeSet
#check sylvester_eq_one_add_prod

-- Complete support theorem signatures.
#check prime_of_mem_sylvesterPrimeSet
#check primeFactors_prod_sylvesterPrimeSet
#check sylvesterPrimeSet_disjoint_next
#check sylvesterPrimeSet_prod_eq_sylvester_prefix
#check sylvesterPrimeSet_prod_eq_of_all_squarefree
#check mem_sylvesterPrimeSet_imp_dvd_sylvester

-- Executed finite convention check.  At stage five, all factors of s₄=1807
-- have been adjoined, so the set has both 13 and 139 rather than one branch.
#eval (List.range 6).map (fun n =>
  (n, [2, 3, 7, 13, 43, 139].map (fun p => decide (p ∈ sylvesterPrimeSet n)),
    (sylvesterPrimeSet n).prod id, (Finset.range n).prod sylvester))

end MullinSecondClaims
