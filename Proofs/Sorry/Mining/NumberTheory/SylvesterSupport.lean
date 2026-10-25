import Sorry.Mining.NumberTheory.MullinSecondClaims

/-!
# The all-prime-factor Sylvester support bridge

This file formalizes Booker's actual finite-set recurrence from
arXiv:1107.3318v2, lines 145--163.  `sylvesterPrimeSet n` is the source set
`S_n`: it starts empty, and stage `n + 1` adjoins every prime factor of one plus
the product of the primes already present.

The source explicitly defines `s₀ = 2`, despite first displaying the family with
an index starting at one.  Thus Lean `sylvesterPrimeSet n` corresponds to source
`S_n`, Lean `MullinSecondClaims.sylvester i` to source `s_i`, and `S_{n+1}`
adjoins the prime factors of `s_n` once the conditional bridge through stage `n`
has been established.

No global squarefreeness conjecture is used below.  The product identity takes
squarefreeness of exactly the terms at indices `i < n` as an explicit hypothesis.
-/
set_option autoImplicit false

namespace MullinSecondClaims

/-- Booker's actual all-factor set recurrence: `sylvesterPrimeSet n` is `S_n`.
The `Nat.primeFactors` boundary at zero is irrelevant to the first stage because
the empty product is one, so the first factored number is two. -/
def sylvesterPrimeSet : ℕ → Finset ℕ
  | 0 => ∅
  | n + 1 =>
      let previous := sylvesterPrimeSet n
      previous ∪ (previous.prod id + 1).primeFactors

/-- Every member of the actual accumulated set is prime. -/
theorem prime_of_mem_sylvesterPrimeSet {n p : ℕ}
    (hp : p ∈ sylvesterPrimeSet n) : Nat.Prime p := by
  induction n with
  | zero => simp [sylvesterPrimeSet] at hp
  | succ n ih =>
      rw [sylvesterPrimeSet, Finset.mem_union] at hp
      exact hp.elim ih Nat.prime_of_mem_primeFactors

/-- Taking prime factors of the product of the current set recovers that set.
This is unconditional: it follows from the fact that the recurrence only inserts
primes, not from the conjectural squarefreeness of Sylvester numbers. -/
theorem primeFactors_prod_sylvesterPrimeSet (n : ℕ) :
    ((sylvesterPrimeSet n).prod id).primeFactors = sylvesterPrimeSet n := by
  exact Nat.primeFactors_prod (fun p hp => prime_of_mem_sylvesterPrimeSet hp)

/-- The old set and the factors to be adjoined at the next step are disjoint.
Consecutiveness, rather than a squarefreeness assumption, supplies freshness. -/
theorem sylvesterPrimeSet_disjoint_next (n : ℕ) :
    Disjoint (sylvesterPrimeSet n)
      (((sylvesterPrimeSet n).prod id + 1).primeFactors) := by
  let P := (sylvesterPrimeSet n).prod id
  have hcop : Nat.Coprime P (P + 1) :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_one_right P)
  simpa only [P, primeFactors_prod_sylvesterPrimeSet] using
    hcop.disjoint_primeFactors

/-- M17's conditional identity for the genuine recurrences.

The hypothesis covers precisely `s₀, …, s_(n-1)`.  The empty case says that the
product of `S₀` and the empty Sylvester prefix are both one. -/
theorem sylvesterPrimeSet_prod_eq_sylvester_prefix (n : ℕ)
    (hsquarefree : ∀ i : ℕ, i < n → Squarefree (sylvester i)) :
    (sylvesterPrimeSet n).prod id = (Finset.range n).prod sylvester := by
  induction n with
  | zero => simp [sylvesterPrimeSet]
  | succ n ih =>
      have hprefix :
          (sylvesterPrimeSet n).prod id = (Finset.range n).prod sylvester :=
        ih (fun i hi => hsquarefree i (Nat.lt_succ_of_lt hi))
      have hnext :
          (sylvesterPrimeSet n).prod id + 1 = sylvester n := by
        rw [hprefix, sylvester_eq_one_add_prod]
        omega
      have hsquareNext :
          Squarefree ((sylvesterPrimeSet n).prod id + 1) := by
        rw [hnext]
        exact hsquarefree n (Nat.lt_succ_self n)
      have hfactorProduct :
          (((sylvesterPrimeSet n).prod id + 1).primeFactors).prod id =
            (sylvesterPrimeSet n).prod id + 1 :=
        Nat.prod_primeFactors_of_squarefree hsquareNext
      rw [sylvesterPrimeSet, Finset.prod_union (sylvesterPrimeSet_disjoint_next n),
        hfactorProduct, Finset.prod_range_succ, hnext, hprefix]

/-- The literal source-wide conditional is an immediate specialization of the
stronger finite-prefix theorem.  The global squarefreeness statement is a
hypothesis here; the admitted conjecture with the same shape is not invoked. -/
theorem sylvesterPrimeSet_prod_eq_of_all_squarefree
    (hsquarefree : ∀ i : ℕ, Squarefree (sylvester i)) (n : ℕ) :
    (sylvesterPrimeSet n).prod id = (Finset.range n).prod sylvester := by
  exact sylvesterPrimeSet_prod_eq_sylvester_prefix n
    (fun i _ => hsquarefree i)

/-- The source's concluding support clause at the same finite index: under the
relevant squarefreeness assumptions, every accumulated prime divides one of the
Sylvester terms already processed. -/
theorem mem_sylvesterPrimeSet_imp_dvd_sylvester (n p : ℕ)
    (hsquarefree : ∀ i : ℕ, i < n → Squarefree (sylvester i))
    (hp : p ∈ sylvesterPrimeSet n) :
    ∃ i : ℕ, i < n ∧ p ∣ sylvester i := by
  induction n with
  | zero => simp [sylvesterPrimeSet] at hp
  | succ n ih =>
      rw [sylvesterPrimeSet, Finset.mem_union] at hp
      rcases hp with hpOld | hpNew
      · obtain ⟨i, hi, hd⟩ :=
          ih (fun j hj => hsquarefree j (Nat.lt_succ_of_lt hj)) hpOld
        exact ⟨i, Nat.lt_succ_of_lt hi, hd⟩
      · refine ⟨n, Nat.lt_succ_self n, ?_⟩
        have hprefix := sylvesterPrimeSet_prod_eq_sylvester_prefix n
          (fun i hi => hsquarefree i (Nat.lt_succ_of_lt hi))
        have hnext : (sylvesterPrimeSet n).prod id + 1 = sylvester n := by
          rw [hprefix, sylvester_eq_one_add_prod]
          omega
        rw [← hnext]
        exact Nat.dvd_of_mem_primeFactors hpNew

#print axioms prime_of_mem_sylvesterPrimeSet
#print axioms primeFactors_prod_sylvesterPrimeSet
#print axioms sylvesterPrimeSet_disjoint_next
#print axioms sylvesterPrimeSet_prod_eq_sylvester_prefix
#print axioms sylvesterPrimeSet_prod_eq_of_all_squarefree
#print axioms mem_sylvesterPrimeSet_imp_dvd_sylvester

end MullinSecondClaims
