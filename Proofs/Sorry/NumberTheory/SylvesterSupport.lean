import Sorry.NumberTheory.MullinSecondClaims

/-!
# The all-prime-factor Sylvester support bridge

Source: Andrew R. Booker, *On Mullin's second sequence of primes*, arXiv:1107.3318v2,
§2 variant 2 (the paragraph defining `S₀` and `s₀`, TeX lines 145--163).
`sylvesterPrimeSet n` is the source's actual finite set `S_n`: it starts empty and
stage `n+1` adjoins **every** prime factor of one plus the product of the current set.
It is not the ordinary least-factor or largest-factor branch. At stage five it contains
both `13` and `139`, the factors of `s₄ = 1807`.

The source explicitly defines `s₀ = 2`, despite first displaying the Sylvester family
with an index starting at one. Lean `sylvesterPrimeSet n` is source `S_n`, and imported
`sylvester i` is source `s_i`, with no shift. `sylvester_eq_one_add_prod` proves the
source's product recurrence including `n = 0`. Once the bridge through stage `n` is
established, `S_(n+1)` adjoins precisely the prime factors of `s_n`. At the empty stage
both set product and Sylvester prefix product are `1`, so the first factored number is
`2`; the empty `Nat.primeFactors 0` convention never drives the recurrence.

## Proven conditional, not a squarefreeness proof

`prime_of_mem_sylvesterPrimeSet` and `primeFactors_prod_sylvesterPrimeSet` are
unconditional invariants. `sylvesterPrimeSet_disjoint_next` uses coprimality of `P`
and `P+1`, not squarefreeness, to establish freshness of all newly adjoined primes.
In the product-identity induction, the local hypothesis `Squarefree (sylvester n)`
is used exactly when replacing the product of its **distinct** prime factors by the
term itself, via `Nat.prod_primeFactors_of_squarefree`; without it this replacement
would discard prime-power multiplicities.

`sylvesterPrimeSet_prod_eq_sylvester_prefix` assumes squarefreeness at exactly the
indices `i < n` and proves the equality of products through that stage. The global-
hypothesis specialization `sylvesterPrimeSet_prod_eq_of_all_squarefree` is the literal
source-wide conditional. `mem_sylvesterPrimeSet_imp_dvd_sylvester` supplies the support
consequence with a witness `i < n`, not an unspecified future term. All hypotheses
are binders: none of these proofs invokes admitted `all_sylvester_numbers_squarefree`.

The source conditional product and generated-prime support clauses are thus proved;
universal Sylvester squarefreeness remains unproved here. Any unconditional transfer
of a prime-divisor density theorem to this set recurrence must first discharge those
hypotheses and specify the density being transferred. The source's “very thin” prose
alone supplies no numerical statement. Reuse this bridge rather than redefining the
all-factor process or assuming it always coincides with Sylvester prefixes.

All named results below have completed proof bodies. Existing focused Lean 4.33.0-rc1
checks reported no transitive `sorryAx`; in-file axiom commands permit renewed checks.
`SylvesterSupportProbe` evaluates only stages `0` through `5` to check indexing and
all-factor conventions, not to prove universal squarefreeness or density.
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

/-- The source's conditional product identity for the genuine recurrences.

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
