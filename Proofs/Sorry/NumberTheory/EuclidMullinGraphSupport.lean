import Sorry.NumberTheory.EuclidMullinGraphClaims

/-!
# Structural support for the actual Euclid--Mullin graph paths

Source context: Booker--Irvine, *The Euclid--Mullin graph*, arXiv:1508.03039v2
(6 March 2016), §2, especially Definitions 2.1/2.7 and Lemma 2.2. The imported
`edgePath`, `endpoint`, `reachable`, `primeTuple`, and `level` retain their actual
arithmetic meanings. These are unconditional support proofs, not proofs of the
admitted coverage, uniqueness, loop, or growth claims in `EuclidMullinGraphClaims`.

Roots may be any positive natural number, not necessarily prime or squarefree.
Legality forces positivity; the empty path is allowed and has label product `1`.
At each step `p ∣ n+1` gives coprimality with the current node. Induction yields
`edgePath_coprime_prod`, and a label occurring again in the tail would divide that
tail's root, contradicting `edgePath_label_not_dvd_root`. Thus `edgePath_primeTuple`
and `edgePath_get_injective` apply to every actual finite path without a distinctness
hypothesis. `reachable_seed_prime_not_dvd_succ` explicitly excludes prime divisors
of the seed from all later edge labels. This is why coverage including a nonempty
seed does not imply all-prime edge coverage, even in its own seeded graph.

For equal endpoints from the same root, `edgePath_prod_eq_of_endpoint_eq` cancels
the positive root. `edgePath_perm_of_endpoint_eq` then uses unique factorization
(`perm_of_prod_eq_prod`, with `Nat.prime_iff` for genuine prime labels) to obtain
permutation, hence equal length. Combining this with `mem_level_iff` proves unique
depth and `level_disjoint`. It proves neither equality of ordered paths nor
`equivalentTuples`: the latter requires equality of *all* positive legal-root sets,
not just a common legal root and equal product. Counts therefore remain counts of
nodes, not paths.

The remaining representation work is the source Lemma 2.2 CRT/congruence-to-root-set
bridge, completeness of bounded prime-list enumerations, and any required
ordered/unordered loop counting correspondence. Reuse the proved coprimality,
nodup, permutation, and depth facts rather than re-proving them or importing an
admitted source claim. All named results here have completed proof bodies; existing
focused Lean 4.33.0-rc1 checks found no transitive `sorryAx`. In-file axiom commands
allow renewed inspection, while `EuclidMullinGraphSupportProbe` checks APIs and small conventions.
-/

set_option autoImplicit false

namespace EuclidMullinGraphClaims

/-- Every label of a legal path is prime, including labels arbitrarily far down the path. -/
theorem edgePath_prime (n : ℕ) (P : List ℕ) (h : edgePath n P) :
    ∀ p ∈ P, Nat.Prime p := by
  induction P generalizing n with
  | nil => simp
  | cons p ps ih =>
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact h.1
      · exact ih (n * p) h.2.2 q hq

/-- The product of all subsequent labels is coprime to the initial seed node.
No squarefreeness or primality assumption is imposed on the seed. -/
theorem edgePath_coprime_prod (n : ℕ) (P : List ℕ) (h : edgePath n P) :
    Nat.Coprime n P.prod := by
  induction P generalizing n with
  | nil => exact Nat.coprime_one_right n
  | cons p ps ih =>
      have hnext : Nat.Coprime n (n + 1) :=
        Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
      have hnp : Nat.Coprime n p := hnext.of_dvd_right h.2.1
      have htail := ih (n * p) h.2.2
      exact hnp.mul_right htail.coprime_mul_right

/-- Each edge label is individually coprime to the original seed. -/
theorem edgePath_label_coprime_root (n : ℕ) (P : List ℕ) (h : edgePath n P)
    (p : ℕ) (hp : p ∈ P) : Nat.Coprime p n := by
  exact ((edgePath_coprime_prod n P h).of_dvd_right (List.dvd_prod hp)).symm

/-- In particular no path label divides the original seed. -/
theorem edgePath_label_not_dvd_root (n : ℕ) (P : List ℕ) (h : edgePath n P)
    (p : ℕ) (hp : p ∈ P) : ¬ p ∣ n := by
  exact (edgePath_prime n P h p hp).coprime_iff_not_dvd.mp
    (edgePath_label_coprime_root n P h p hp)

/-- Primes cannot recur: a previous label already divides the current node. -/
theorem edgePath_nodup (n : ℕ) (P : List ℕ) (h : edgePath n P) : P.Nodup := by
  induction P generalizing n with
  | nil => exact List.nodup_nil
  | cons p ps ih =>
      apply List.nodup_cons.mpr
      refine ⟨?_, ih (n * p) h.2.2⟩
      intro hp
      exact edgePath_label_not_dvd_root (n * p) ps h.2.2 p hp
        (Nat.dvd_mul_left p n)

/-- Thus every actual ordered edge list satisfies `primeTuple`. -/
theorem edgePath_primeTuple (n : ℕ) (P : List ℕ) (h : edgePath n P) :
    primeTuple P := by
  exact ⟨edgePath_nodup n P h, edgePath_prime n P h⟩

/-- Distinct edge positions have distinct labels. -/
theorem edgePath_get_injective (n : ℕ) (P : List ℕ) (h : edgePath n P) :
    Function.Injective P.get := by
  exact List.nodup_iff_injective_get.mp (edgePath_nodup n P h)

/-- Every endpoint remains a multiple of its seed (even for the empty list). -/
theorem root_dvd_endpoint (n : ℕ) (P : List ℕ) : n ∣ endpoint n P := by
  exact Nat.dvd_mul_right n P.prod

/-- Reachability preserves divisibility by the seed. -/
theorem reachable_root_dvd (n m : ℕ) (h : reachable n m) : n ∣ m := by
  obtain ⟨P, _, rfl⟩ := h
  exact root_dvd_endpoint n P

/-- A prime already in the seed can never label an outgoing edge at any
reachable node. This includes the seed node itself and makes the seed exception explicit. -/
theorem reachable_seed_prime_not_dvd_succ (n m p : ℕ) (h : reachable n m)
    (hp : Nat.Prime p) (hpn : p ∣ n) : ¬ p ∣ m + 1 := by
  have hpm : p ∣ m := hpn.trans (reachable_root_dvd n m h)
  intro hs
  exact hp.not_dvd_one ((Nat.dvd_add_iff_right hpm).mpr hs)

/-- Equal endpoints from the same positive seed have equal label products. -/
theorem edgePath_prod_eq_of_endpoint_eq (n : ℕ) (P Q : List ℕ)
    (hP : edgePath n P) (he : endpoint n P = endpoint n Q) : P.prod = Q.prod := by
  exact Nat.mul_left_cancel (edgePath_pos n P hP) he

/-- Unique prime factorization gives permutation equivalence of any two legal
paths from the same root with equal endpoint. This is NOT equality of ordered paths
and does not assert equality of their sets of legal roots (`equivalentTuples`). -/
theorem edgePath_perm_of_endpoint_eq (n : ℕ) (P Q : List ℕ)
    (hP : edgePath n P) (hQ : edgePath n Q)
    (he : endpoint n P = endpoint n Q) : P.Perm Q := by
  exact perm_of_prod_eq_prod (edgePath_prod_eq_of_endpoint_eq n P Q hP he)
    (fun p hp => Nat.prime_iff.mp (edgePath_prime n P hP p hp))
    (fun q hq => Nat.prime_iff.mp (edgePath_prime n Q hQ q hq))

/-- Every node has a well-defined depth from a fixed root, despite possible loops. -/
theorem edgePath_length_eq_of_endpoint_eq (n : ℕ) (P Q : List ℕ)
    (hP : edgePath n P) (hQ : edgePath n Q)
    (he : endpoint n P = endpoint n Q) : P.length = Q.length := by
  exact (edgePath_perm_of_endpoint_eq n P Q hP hQ he).length_eq

/-- A legal root-1 path to a level-k node must have exactly k edges. -/
theorem edgePath_length_eq_of_mem_level (P : List ℕ) (hP : edgePath 1 P)
    (k : ℕ) (hm : endpoint 1 P ∈ level k) : P.length = k := by
  obtain ⟨Q, hlen, hQ, he⟩ := (mem_level_iff k (endpoint 1 P)).mp hm
  exact (edgePath_length_eq_of_endpoint_eq 1 P Q hP hQ he.symm).trans hlen

/-- Different levels cannot share a node. Counts remain counts of nodes, not paths. -/
theorem level_disjoint (i j : ℕ) (hij : i ≠ j) : Disjoint (level i) (level j) := by
  apply Finset.disjoint_left.mpr
  intro m hi hj
  obtain ⟨P, hlen, hP, he⟩ := (mem_level_iff i m).mp hi
  have hlen' := edgePath_length_eq_of_mem_level P hP j (he.symm ▸ hj)
  exact hij (hlen.symm.trans hlen')

#print axioms edgePath_prime
#print axioms edgePath_coprime_prod
#print axioms edgePath_label_coprime_root
#print axioms edgePath_label_not_dvd_root
#print axioms edgePath_nodup
#print axioms edgePath_primeTuple
#print axioms edgePath_get_injective
#print axioms root_dvd_endpoint
#print axioms reachable_root_dvd
#print axioms reachable_seed_prime_not_dvd_succ
#print axioms edgePath_prod_eq_of_endpoint_eq
#print axioms edgePath_perm_of_endpoint_eq
#print axioms edgePath_length_eq_of_endpoint_eq
#print axioms edgePath_length_eq_of_mem_level
#print axioms level_disjoint

end EuclidMullinGraphClaims
