import Sorry.NumberTheory.SylvesterSupport

/-!
# Sylvester all-factor bridge probes

Checks the prime-factor, coprime-disjointness, and product APIs, prints the genuine
recurrences, and checks each conditional support signature for Booker,
arXiv:1107.3318v2, §2 variant 2. The bounded evaluation compares the set product and
Sylvester prefix product at stages `0,…,5`, using candidate-membership flags to expose
both `13` and `139` at stage five. The paired products are
`1,2,6,42,1806,3263442`. This checks empty-stage indexing and all-factor conventions;
it does not prove universal squarefreeness or remove the bridge's explicit hypotheses.
-/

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
