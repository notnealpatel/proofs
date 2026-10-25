import Sorry.NumberTheory.ChuaSupport

/-!
# Chua support API probes

Checks the squarefree/coprime, prime-factor, finite-product, and reindexing APIs used
in `ChuaSupport`, prints the actual imported orbit definitions, and checks all support
signatures. This is an elaboration diagnostic for Booker's divisor/subset formulation
(arXiv:1605.08929v1, Introduction paragraph 5), not a proof of a coverage or quadratic-
character conjecture. Proof dependencies are inspected by the support module's axiom
commands, not established by `#check` alone.
-/

set_option autoImplicit false

-- Exact API names and binders for the support proofs.
#check Nat.coprime_of_squarefree_mul
#check Nat.squarefree_mul_iff
#check Nat.Prime.dvd_mul
#check Nat.Prime.coprime_iff_not_dvd
#check Prime.squarefree
#check Nat.dvd_add_iff_left
#check Nat.dvd_add_iff_right
#check Prime.dvd_finsetProd_iff
#check Finset.dvd_prod_of_mem
#check Nat.mul_div_cancel'
#check Nat.div_mul_cancel
#check Nat.div_eq_of_eq_mul_left
#check Nat.coprime_of_dvd
#check Finset.prod_sdiff
#check Finset.prod_dvd_prod_of_subset
#check Nat.squarefree_iff_prime_squarefree
#check Nat.prod_primeFactors_of_squarefree
#check Nat.primeFactors_prod
#check Nat.primeFactors_mono
#check Squarefree.squarefree_of_dvd
#check Finset.prod_image
#check Finset.image_injective
#check Finset.subset_image_iff
#check Finset.prod_bij

namespace EuclidMullinClaims

-- Meaning-bearing objects are the imported existing definitions.
#print chua
#print chuaProduct
#print factorProduct

-- All complete elaborated support signatures.
#check prime_not_dvd_divisor_sum
#check prime_not_dvd_factorProduct
#check coprime_factorProduct
#check chuaProduct_succ
#check chuaProduct_squarefree
#check chua_not_dvd_prefix
#check chua_dvd_prefix
#check chua_ne_of_lt
#check chua_injective
#check squarefree_mem_divisors_iff_subset_product
#check chua_primeFactors_prod
#check chuaProduct_primeFactors
#check chua_subset_product_injective
#check chua_subset_product_pos
#check chua_mem_divisors_iff_subset_product
#check chua_mem_divisors_iff_unique_subset_product
#check chua_complement_product
#check chua_subset_product_boundaries
#check factorProduct_chua_eq_subset_product
#check chua_dvd_subset_choice
#check chua_le_prime_dvd_subset_choice
#check chua_zero

end EuclidMullinClaims
