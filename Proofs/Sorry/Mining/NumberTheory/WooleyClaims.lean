import Sorry.Mining.NumberTheory.EuclidMullin
import NumberComplexity.A137328Refutation

/-!
# Wooley: resolved prime-generator statements (not new open conjectures)

Primary: Trevor D. Wooley, *A superpowered Euclidean prime generator*,
arXiv:1607.05267v1, 17 July 2016. The entire retained TeX is `WooleyPrimary.tex`.
See `WooleySourceAudit.md` for the complete inventory and deduplication.

The only open conjecture in this paper is already the imported
`EuclidMullinClaims.euclidMullin_covers_every_prime`; it is NOT re-admitted here.
Six admitted theorems below translate precise, resolved source results (including
an affirmative reader exercise), not six new conjectures or six Lean proofs.
All other named theorems are independently proved support and boundary facts.
Source p₁ is Lean index 0. Prefix index k contains k+1 terms and starts at 2.
-/

set_option autoImplicit false

namespace WooleyClaims

/-- Right-associated tower, with natural subtraction. Used on n > 1 in the lemma. -/
def towerMinusOne (n : ℕ) : ℕ := n ^ (n ^ n) - 1

/-- Literal real-log ceiling from TeX239, not an unproved replacement by Nat.clog. -/
noncomputable def reducedTowerMinusOne (n : ℕ) : ℕ :=
  n ^ (n ^ ⌈Real.log (n : ℝ) / Real.log 2⌉₊) - 1

/-- Actual deterministic prefix recursion for a fixed integer-valued rule F.
The prefix at index 0 contains the source's explicit initial prime 2. -/
def generatedProduct (F : ℕ → ℕ) : ℕ → ℕ
  | 0 => 2
  | k + 1 => generatedProduct F k * Nat.minFac (F (generatedProduct F k))

/-- The actual labels: p₁=2, and p_(k+2) uses the prefix through p_(k+1). -/
def generatedPrime (F : ℕ → ℕ) : ℕ → ℕ
  | 0 => 2
  | k + 1 => Nat.minFac (F (generatedProduct F k))

/-- Least divisor exceeding one. This explicitly includes composite competitors,
and still makes sense for the integer 0 (whose least such divisor is 2). -/
def leastDivisorOverOne (a p : ℕ) : Prop :=
  1 < p ∧ p ∣ a ∧ ∀ d : ℕ, 1 < d → d ∣ a → p ≤ d

/-- The exact prime-domain minimum, not merely a fresh prime. -/
def smallestPrimeNotDividing (n p : ℕ) : Prop :=
  Nat.Prime p ∧ ¬ p ∣ n ∧ ∀ q : ℕ, Nat.Prime q → ¬ q ∣ n → p ≤ q

/-- Strictly exceeding N; all competing primes are quantified explicitly. -/
def smallestPrimeAbove (N p : ℕ) : Prop :=
  Nat.Prime p ∧ N < p ∧ ∀ q : ℕ, Nat.Prime q → N < q → p ≤ q

/-! ## Independent support, no source-result admission used -/

theorem generatedProduct_pos (F : ℕ → ℕ) : ∀ k : ℕ, 0 < generatedProduct F k
  | 0 => by norm_num [generatedProduct]
  | k + 1 => Nat.mul_pos (generatedProduct_pos F k) (Nat.minFac_pos _)

theorem generatedProduct_eq_prod (F : ℕ → ℕ) (k : ℕ) :
    generatedProduct F k = (Finset.range (k + 1)).prod (generatedPrime F) := by
  induction k with
  | zero => simp [generatedProduct, generatedPrime]
  | succ k ih =>
      rw [generatedProduct, Finset.prod_range_succ, ← ih]
      rfl

theorem generatedPrime_zero (F : ℕ → ℕ) : generatedPrime F 0 = 2 := rfl

theorem towerMinusOne_gt_one (n : ℕ) (hn : 1 < n) : 1 < towerMinusOne n := by
  have he : 2 ≤ n ^ n := le_trans hn (Nat.le_self_pow (by omega) n)
  have hpow : n ^ 2 ≤ n ^ (n ^ n) := Nat.pow_le_pow_right (by omega) he
  have hn2 : 4 ≤ n ^ 2 := by nlinarith
  unfold towerMinusOne
  omega

theorem towerLeastFactor_prime (n : ℕ) (hn : 1 < n) :
    Nat.Prime (Nat.minFac (towerMinusOne n)) :=
  Nat.minFac_prime (by have := towerMinusOne_gt_one n hn; omega)

theorem minFac_is_leastDivisor (a : ℕ) (ha : a ≠ 1) :
    leastDivisorOverOne a (Nat.minFac a) := by
  refine ⟨(Nat.minFac_prime ha).one_lt, Nat.minFac_dvd a, ?_⟩
  intro d hd hda
  exact Nat.minFac_le_of_dvd hd hda

/-- Both boundary values are proved explicitly: totalized minFac 0 = 2,
but minFac 1 = 1 and is NOT a least divisor exceeding one. -/
theorem minFac_boundaries : Nat.minFac 0 = 2 ∧ Nat.minFac 1 = 1 := by simp

/-- At N=0 and N=1 the final source refinement has integer value 0, not 1. -/
theorem factorialRefinement_boundaries :
    Nat.factorial 0 ^ Nat.factorial 0 - 1 = 0 ∧
      Nat.factorial 1 ^ Nat.factorial 1 - 1 = 0 ∧
      leastDivisorOverOne 0 2 ∧ smallestPrimeAbove 0 2 ∧ smallestPrimeAbove 1 2 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact ⟨by omega, dvd_zero _, fun d hd _ => hd⟩
  · exact ⟨Nat.prime_two, by omega, fun q hq _ => hq.two_le⟩
  · exact ⟨Nat.prime_two, by omega, fun q hq _ => hq.two_le⟩

/-! ## Six resolved source assertions: admitted translations, NOT completed proofs -/

/-- W06, source Theorem 1, TeX210–213. The actual recursively generated prime
at source index k+1 is the (k+1)-st smallest prime. -/
theorem superpowered_generator_in_prime_order :
    ∀ k : ℕ, generatedPrime towerMinusOne k = Nat.nth Nat.Prime k := by
  sorry

/-- W07, source Lemma 2, TeX222–234. Domain n>1, no squarefree hypothesis.
The minimum prime divisor is the smallest prime absent from n's factors. -/
theorem tower_leastFactor_is_smallest_absent :
    ∀ n : ℕ, 1 < n →
      smallestPrimeNotDividing n (Nat.minFac (towerMinusOne n)) := by
  sorry

/-- W08, TeX236–239: the same explicit seed and recurrence with the literal
ceil(log n/log 2) reduced exponent still give every prime IN ORDER. -/
theorem reduced_generator_in_prime_order :
    ∀ k : ℕ, generatedPrime reducedTowerMinusOne k = Nat.nth Nat.Prime k := by
  sorry

/-- W09, TeX240–242. k≥1, n is the product of the first k primes, and q is
the next prime. ALL primes p with q≤p<2q divide the tower-minus-one value.
The accepted `primorialFirst` is imported, not copied or identified by name alone. -/
theorem interval_primes_dvd_tower :
    ∀ k : ℕ, 1 ≤ k → ∀ p : ℕ, Nat.Prime p →
      Nat.nth Nat.Prime k ≤ p → p < 2 * Nat.nth Nat.Prime k →
        p ∣ towerMinusOne (Candidates.A137328Refutation.primorialFirst k) := by
  sorry

/-- W10, source Theorem 3, TeX249–253. N>1; the factorial tower minimum is
both the smallest prime STRICTLY above N and the least divisor >1. -/
theorem factorial_tower_next_prime :
    ∀ N : ℕ, 1 < N →
      smallestPrimeAbove N (Nat.minFac (towerMinusOne (Nat.factorial N))) ∧
        leastDivisorOverOne (towerMinusOne (Nat.factorial N))
          (Nat.minFac (towerMinusOne (Nat.factorial N))) := by
  sorry

/-- W11, affirmative reader exercise, TeX253–256. The source says EVERY
natural N; no N>1 restriction is silently added. At 0 and 1 the integer is 0
and 2 is genuinely its least divisor exceeding one, as proved above. -/
theorem factorial_refinement_next_prime :
    ∀ N : ℕ,
      let a := Nat.factorial N ^ Nat.factorial N - 1
      smallestPrimeAbove N (Nat.minFac a) ∧ leastDivisorOverOne a (Nat.minFac a) := by
  sorry

#print axioms generatedProduct_pos
#print axioms generatedProduct_eq_prod
#print axioms generatedPrime_zero
#print axioms towerMinusOne_gt_one
#print axioms towerLeastFactor_prime
#print axioms minFac_is_leastDivisor
#print axioms minFac_boundaries
#print axioms factorialRefinement_boundaries
#print axioms superpowered_generator_in_prime_order
#print axioms tower_leastFactor_is_smallest_absent
#print axioms reduced_generator_in_prime_order
#print axioms interval_primes_dvd_tower
#print axioms factorial_tower_next_prime
#print axioms factorial_refinement_next_prime

end WooleyClaims
