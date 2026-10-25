import Mathlib

/-!
# Euclid--Mullin, Chua, and Booker's residue-set questions

Primary source: Andrew R. Booker, *A variant of the Euclid--Mullin sequence containing
every prime*, arXiv:1605.08929v1 (28 May 2016), also *Journal of Integer Sequences*
19 (2016), Article 16.6.4. The five admitted declarations correspond to Introduction
paragraph 2 (ordinary coverage and path existence), paragraph 5 (Chua coverage and
Alekseyev's rule), and the opening of §2 (`S_q`). “Open” below describes this source
version; no later-literature status survey or comparison with the journal version is
claimed. The source's proved main theorem concerns a different, generalized choice path.

## Objects, indexing, and interpretations

Lean sequences are zero-indexed: `euclidMullin 0` and `chua 0` are source `p₁`.
`ordinaryProduct n` and `chuaProduct n` contain precisely the first `n` terms, with
empty product `1`. A000945 chooses the least prime factor of `N+1`. Chua's A167604
chooses the least prime globally available among all complementary-subset sums, using
`minFac (∏ d ∣ N, (d + N/d))`, not a minimum within a preselected subset.

The source first defines ordinary Euclid sequences from an arbitrary finite prime seed,
then asks whether there is “any Euclid sequence” containing every prime. The declaration
`exists_ordinaryEuclid_path_covering_every_prime` retains the literal existential seed
and a complete infinite ordinary `1+product` path. Coverage includes the seed. The
conventional empty-seed reading is a different specialization; neither its equivalence
to this statement nor coverage from every seed is asserted. Primary Mullin/Shanks texts
would be needed to settle the intended convention. Union-of-paths edge coverage in the
ordinary graph is also different: seed primes never label later edges from their seed
product, and that product need not be reachable from `1`.

`NegIsNonzeroSquareModPrime N p` expresses that `-N` is a nonzero square in `ZMod p`.
For odd prime `p` this is Legendre symbol `1`. The source's “always” leaves the initial
denominator `2` undefined in ordinary Legendre notation. The declaration records the
forced first term separately and applies the constraint from `n ≥ 1`. Its predicate at
`2` is an explicit extension, not a source Legendre-symbol identity. Since later prefixes
contain `2`, they admit no nonzero-square candidate at `2`.

`lowerPrimeProduct q` is the product of primes strictly below `q`. Positive divisors are
exactly the squarefree `(q-1)`-smooth integers in the source. `S_q` is their image as a
*set* of nonzero residues: collisions are discarded. The target uses representatives
`0 < a < q`; it excludes `5,7` without asserting failure at either. The source proves
only `#S_q > (q-1)/2`, a useful partial target, not the admitted full-coverage claim.

## Proved support and next obligations

The support proofs below establish positivity, prime/divisor/minimum facts, initial
ordinary term `2`, and exact prefix-product identities. They do not use the five admitted
claims. `ChuaSupport` additionally proves prefix squarefreeness, freshness, injectivity,
the unique divisor/index-subset correspondence, exact complement quotient, full product
reindexing, and global subset-choice leastness. Reuse those results rather than assuming
that the divisor formulation already provides the subset bridge.

For Alekseyev's rule, a selected divisor sum supplies `d² = -N` modulo the new prime;
freshness makes `d` invertible. Formalize this necessary nonzero-square condition first.
The conjectural reverse step is that the *least* prime satisfying the condition is
realizable by a divisor of the actual prefix; solvability by an arbitrary residue does
not supply that divisor. For `S_q`, first construct the divisor-image/unit-group bridge
and prove the source's weaker cardinality bound without confusing it with equality.

## Related source results and obstacles not encoded as conjectures

Booker's main theorem states: from **every** finite prime seed there **exists** a
complementary-subset generalized Euclid path covering every prime. It proves neither
ordinary path existence nor coverage of deterministic Chua. The proof first reaches the
least missing prime by a finite generalized continuation, then iterates and concatenates
such continuations; the finite-to-infinite construction is an additional obligation.
Freshness, the update of divisor residues from `S` to `S ∪ pS`, and termination of the
finite residue-set stabilization must be carried through actual changing states.

In the proposition's proof, after choosing `(p/q) = -1` and setting `n' = pn`, the printed
claim `(-n'/p) = 1` is false: that symbol is `0` because `p ∣ n'`. The needed conclusion
appears to be `(-n'/q) = 1`. This is an explicit apparent denominator typo, not a silently
adopted correction; compare the journal text or an erratum before translating that proof.
The full argument also needs the cited squarefree-density estimate, Hasse/Weil curve
bounds, and unsupplied direct finite checks (including `q = 7,13` at the end).

The largest-factor ordinary sequence's infinitely many omissions and Pomerance's
least-unused-prime divisor-of-`d+1` coverage/order are reported resolved, not new open
claims. Pomerance requires freshness explicitly and is not Chua. “Very thin” has no
specified density here. Finite computations of prefixes or residues do not settle any
of the five admissions. The in-file axiom commands separate support dependencies from
`sorryAx`; documentation is not a fresh compiler or axiom audit.
-/

set_option autoImplicit false

namespace EuclidMullinClaims

open Finset

/-! ## The ordinary deterministic orbit and A000945 -/

/-- Prefix products for the ordinary least-prime-factor construction.  The initial
empty product is `1`, and the successor operation multiplies by the least prime factor
of `N + 1`. -/
def ordinaryProduct : ℕ → ℕ
  | 0 => 1
  | n + 1 => ordinaryProduct n * Nat.minFac (ordinaryProduct n + 1)

/-- The zero-indexed Euclid--Mullin sequence A000945. -/
def euclidMullin (n : ℕ) : ℕ :=
  Nat.minFac (ordinaryProduct n + 1)

/-- Every ordinary prefix product is positive. -/
theorem ordinaryProduct_pos : ∀ n : ℕ, 0 < ordinaryProduct n
  | 0 => by simp [ordinaryProduct]
  | n + 1 => by
      rw [ordinaryProduct]
      apply Nat.mul_pos (ordinaryProduct_pos n)
      exact (Nat.minFac_prime (by have := ordinaryProduct_pos n; omega)).pos

/-- Every term selected by the deterministic ordinary orbit is prime. -/
theorem euclidMullin_prime (n : ℕ) : Nat.Prime (euclidMullin n) := by
  exact Nat.minFac_prime (by have := ordinaryProduct_pos n; omega)

/-- The orbit's successor equation. -/
theorem ordinaryProduct_succ (n : ℕ) :
    ordinaryProduct (n + 1) = ordinaryProduct n * euclidMullin n := by
  rfl

/-- `ordinaryProduct n` really is the product of precisely the first `n` terms. -/
theorem ordinaryProduct_eq_prod_range (n : ℕ) :
    ordinaryProduct n = (Finset.range n).prod euclidMullin := by
  induction n with
  | zero => simp [ordinaryProduct]
  | succ n ih =>
      rw [ordinaryProduct, Finset.prod_range_succ, ← ih]
      rfl

/-- Each term divides one plus the product of its predecessors. -/
theorem euclidMullin_dvd (n : ℕ) : euclidMullin n ∣ ordinaryProduct n + 1 := by
  exact Nat.minFac_dvd _

/-- Each term is the least prime divisor of one plus the predecessor product. -/
theorem euclidMullin_le_prime_dvd (n p : ℕ) (hp : Nat.Prime p)
    (hdvd : p ∣ ordinaryProduct n + 1) : euclidMullin n ≤ p := by
  exact Nat.minFac_le_of_dvd hp.two_le hdvd

/-- The forced initial term is `2`; Lean index `0` is source index `1`. -/
theorem euclidMullin_zero : euclidMullin 0 = 2 := by
  norm_num [euclidMullin, ordinaryProduct, Nat.minFac]

/-- **C1 (open, Introduction paragraph 2).** Mullin's question: the one specific,
deterministic least-factor orbit A000945 contains every prime. -/
theorem euclidMullin_covers_every_prime :
    ∀ q : ℕ, Nat.Prime q → ∃ n : ℕ, euclidMullin n = q := by
  sorry

/-! ## Arbitrary ordinary Euclid paths -/

/-- `ordinaryEuclidFrom P a` says that `P` is a finite prime seed and `a` is the
entire subsequent branching path.  Each new term is a prime divisor of one plus the
seed product times the product of all earlier path terms.  Freshness from the seed and
injectivity are included explicitly, rather than silently inferred from the recurrence. -/
def ordinaryEuclidFrom (P : Finset ℕ) (a : ℕ → ℕ) : Prop :=
  (∀ p ∈ P, Nat.Prime p) ∧
    Function.Injective a ∧
    (∀ n, a n ∉ P) ∧
    ∀ n, Nat.Prime (a n) ∧
      a n ∣ 1 + P.prod id * (Finset.range n).prod a

/-- Coverage for a seeded path includes both the seed and all subsequent terms. -/
def coversSeedAndPath (P : Finset ℕ) (a : ℕ → ℕ) : Prop :=
  ∀ q : ℕ, Nat.Prime q → q ∈ P ∨ ∃ n : ℕ, a n = q

/-- **C2 (open, Introduction paragraph 2).** There exist a finite prime seed and an
ordinary Euclid path from it whose seed/path union covers every prime.

The source sentence says “any Euclid sequence” after defining Euclid sequences with a
finite seed.  It does not say “for every seed”; this declaration retains the literal
existential seed rather than strengthening that ambiguity to a universal assertion. -/
theorem exists_ordinaryEuclid_path_covering_every_prime :
    ∃ (P : Finset ℕ) (a : ℕ → ℕ),
      ordinaryEuclidFrom P a ∧ coversSeedAndPath P a := by
  sorry

/-! ## Chua's deterministic generalized-Euclid orbit (A167604) -/

/-- Booker's divisor-product formulation of all generalized choices at prefix product
`N`: `∏_{d ∣ N} (d + N/d)`.  `Nat.divisors` is safe here because the orbit is proved
positive before its divisor facts are used. -/
def factorProduct (N : ℕ) : ℕ :=
  N.divisors.prod (fun d => d + N / d)

/-- For positive `N`, the divisor product is greater than one. -/
theorem one_lt_factorProduct {N : ℕ} (hN : 0 < N) : 1 < factorProduct N := by
  have hmem : N ∈ N.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hN.ne'⟩
  have hrest : 0 < (N.divisors.erase N).prod (fun d => d + N / d) := by
    apply Finset.prod_pos
    intro d hd
    have hdmem : d ∈ N.divisors := (Finset.mem_erase.mp hd).2
    have hdpos : 0 < d :=
      Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hdmem).1 hN
    exact Nat.add_pos_left hdpos _
  have hdecomp := Finset.mul_prod_erase N.divisors (fun d => d + N / d) hmem
  change (N + N / N) * (N.divisors.erase N).prod (fun d => d + N / d) = factorProduct N at hdecomp
  calc
    1 < N + N / N := by rw [Nat.div_self hN]; omega
    _ ≤ (N + N / N) * (N.divisors.erase N).prod (fun d => d + N / d) :=
      Nat.le_mul_of_pos_right _ hrest
    _ = factorProduct N := hdecomp

/-- Prefix products for Chua's sequence.  At each stage this multiplies by the least
prime factor of Booker's complete divisor product, so it represents the global least
available prime rather than an arbitrary subset choice. -/
def chuaProduct : ℕ → ℕ
  | 0 => 1
  | n + 1 => chuaProduct n * Nat.minFac (factorProduct (chuaProduct n))

/-- The zero-indexed Chua sequence A167604. -/
def chua (n : ℕ) : ℕ :=
  Nat.minFac (factorProduct (chuaProduct n))

/-- Every Chua prefix product is positive. -/
theorem chuaProduct_pos : ∀ n : ℕ, 0 < chuaProduct n
  | 0 => by simp [chuaProduct]
  | n + 1 => by
      rw [chuaProduct]
      apply Nat.mul_pos (chuaProduct_pos n)
      exact (Nat.minFac_prime (one_lt_factorProduct (chuaProduct_pos n)).ne').pos

/-- Every term selected by the deterministic Chua orbit is prime. -/
theorem chua_prime (n : ℕ) : Nat.Prime (chua n) := by
  exact Nat.minFac_prime (one_lt_factorProduct (chuaProduct_pos n)).ne'

/-- The Chua prefix product is the product of exactly the preceding Chua terms. -/
theorem chuaProduct_eq_prod_range (n : ℕ) :
    chuaProduct n = (Finset.range n).prod chua := by
  induction n with
  | zero => simp [chuaProduct]
  | succ n ih =>
      rw [chuaProduct, Finset.prod_range_succ, ← ih]
      rfl

/-- **C3 (open, Introduction paragraph 5).** Chua's one specific deterministic
sequence A167604 contains every prime. -/
theorem chua_covers_every_prime :
    ∀ q : ℕ, Nat.Prime q → ∃ n : ℕ, chua n = q := by
  sorry

/-- A transparent quadratic-residue predicate: `-N` is the square of a nonzero element
of `ZMod p`, and `p` is prime.  For odd prime `p` this is exactly the condition that the
Legendre symbol `(-N/p)` is `1`.  At `p = 2` it is an explicitly chosen conventional
extension, not a claim that the source's Legendre symbol was defined there. -/
def NegIsNonzeroSquareModPrime (N p : ℕ) : Prop :=
  Nat.Prime p ∧
    ∃ x : ZMod p, x ≠ 0 ∧ x ^ 2 = -(N : ZMod p)

/-- **C4 (open, Introduction paragraph 5; attributed there to Alekseyev).** The source's
initial boundary term is recorded separately.  At every later stage (`n ≥ 1`, hence after
the source's first term), the actual next Chua prime satisfies the nonzero-square
constraint and is no larger than every prime satisfying it.  Together these say it is
the least such prime, without silently applying a Legendre symbol at denominator `2`. -/
theorem alekseyev_least_quadratic_residue_prime :
    chua 0 = 2 ∧
      ∀ n : ℕ, 1 ≤ n →
        NegIsNonzeroSquareModPrime (chuaProduct n) (chua n) ∧
          ∀ p : ℕ, NegIsNonzeroSquareModPrime (chuaProduct n) p → chua n ≤ p := by
  sorry

/-! ## Booker's residue set `S_q` -/

/-- The product of all primes strictly below `q`. -/
def lowerPrimeProduct (q : ℕ) : ℕ :=
  ((Finset.range q).filter Nat.Prime).prod id

/-- **C5 (open expectation from computation, §2 opening).** For a prime
`q ∉ {5,7}`, every nonzero residue modulo `q` is represented by a positive divisor of
the product of the primes below `q`.  Since that product is squarefree, this is precisely
Booker's set `S_q` of squarefree `(q-1)`-smooth positive integers, expressed without an
unproved conversion to a unit-group representation. -/
theorem booker_Sq_covers_all_units :
    ∀ q : ℕ, Nat.Prime q → q ≠ 5 → q ≠ 7 →
      ∀ a : ℕ, 0 < a → a < q →
        ∃ d : ℕ, 0 < d ∧ d ∣ lowerPrimeProduct q ∧ d % q = a := by
  sorry

/-! ## Axiom audit

The first group consists only of proved support lemmas and should have no `sorryAx`.
Each of the five source claims is deliberately admitted and should report `sorryAx`.
-/
#print axioms ordinaryProduct_pos
#print axioms euclidMullin_prime
#print axioms ordinaryProduct_succ
#print axioms ordinaryProduct_eq_prod_range
#print axioms euclidMullin_dvd
#print axioms euclidMullin_le_prime_dvd
#print axioms euclidMullin_zero
#print axioms one_lt_factorProduct
#print axioms chuaProduct_pos
#print axioms chua_prime
#print axioms chuaProduct_eq_prod_range

#print axioms euclidMullin_covers_every_prime
#print axioms exists_ordinaryEuclid_path_covering_every_prime
#print axioms chua_covers_every_prime
#print axioms alekseyev_least_quadratic_residue_prime
#print axioms booker_Sq_covers_all_units

end EuclidMullinClaims
