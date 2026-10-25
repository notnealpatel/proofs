import Sorry.Mining.NumberTheory.GraphSupport
set_option autoImplicit false

-- Exact compiler probes following leandoc lookup and focused source inspection.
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
