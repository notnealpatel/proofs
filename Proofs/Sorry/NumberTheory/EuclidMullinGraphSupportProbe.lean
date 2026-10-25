import Sorry.NumberTheory.EuclidMullinGraphSupport

/-!
# Euclid--Mullin graph support probes

Checks the arithmetic, list-prime-factorization, and finite-set APIs used by
`EuclidMullinGraphSupport`, prints the actual path/endpoint/tuple objects, and checks all support
signatures. The examples reject the empty path at root zero and verify paths from
roots `1` and `4`; the squareful root `4` confirms that squarefreeness is not required.
These are kernel-checked finite convention tests for the graph of Booker--Irvine,
arXiv:1508.03039v2, not proofs of coverage, unique paths, loops, or asymptotics.
-/

set_option autoImplicit false

-- Exact APIs for coprimality, distinct labels, and prime-product uniqueness.
#check Nat.coprime_self_add_right
#check Nat.coprime_one_right
#check Nat.Coprime.coprime_dvd_right
#check Nat.Coprime.coprime_mul_right
#check Nat.Coprime.coprime_mul_left
#check Nat.Coprime.mul_right
#check Nat.Coprime.of_dvd_right
#check Nat.Prime.coprime_iff_not_dvd
#check Nat.Prime.not_dvd_one
#check Nat.dvd_add_iff_right
#check Nat.mul_left_cancel
#check Nat.prime_iff
#check List.dvd_prod
#check List.nodup_cons
#check perm_of_prod_eq_prod
#check List.Perm.prod_eq
#check List.Perm.length_eq
#check List.nodup_iff_injective_get
#check Finset.disjoint_left

#print EuclidMullinGraphClaims.edgePath
#print EuclidMullinGraphClaims.endpoint
#print EuclidMullinGraphClaims.primeTuple
#check EuclidMullinGraphClaims.edgePath_pos
#check EuclidMullinGraphClaims.mem_level_iff

-- Complete elaborated signatures of all fifteen named supports.
open EuclidMullinGraphClaims
#check edgePath_prime
#check edgePath_coprime_prod
#check edgePath_label_coprime_root
#check edgePath_label_not_dvd_root
#check edgePath_nodup
#check edgePath_primeTuple
#check edgePath_get_injective
#check root_dvd_endpoint
#check reachable_root_dvd
#check reachable_seed_prime_not_dvd_succ
#check edgePath_prod_eq_of_endpoint_eq
#check edgePath_perm_of_endpoint_eq
#check edgePath_length_eq_of_endpoint_eq
#check edgePath_length_eq_of_mem_level
#check level_disjoint

-- Kernel-checked convention tests, not source-conjecture proofs.
example : ¬ edgePath 0 [] := by norm_num [edgePath]
example : edgePath 1 [2, 3, 7] := by norm_num [edgePath]
example : edgePath 4 [5] := by norm_num [edgePath]
