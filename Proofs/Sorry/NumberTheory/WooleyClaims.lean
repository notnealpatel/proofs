import Sorry.NumberTheory.EuclidMullin
import NumberComplexity.A137328Refutation

/-!
# Wooley: resolved prime-generator statements, with Lean proofs still admitted

Primary source: Trevor D. Wooley, *A superpowered Euclidean prime generator*,
arXiv:1607.05267v1 (17 July 2016); journal DOI 10.4169/amer.math.monthly.124.4.351.
The available v1 TeX was read completely. Domains below follow that primary text;
the journal version was not compared. Source anchors are Theorem 1, Lemma 2 and its
proof, the three following observations, Theorem 3, and the final reader exercise.
The six admitted declarations translate **resolved source results**, including that
affirmative exercise, not new conjectures or completed Lean proofs. The sole open
conjecture in this paper is the imported ordinary deterministic coverage assertion
`EuclidMullinClaims.euclidMullin_covers_every_prime`, which is not re-admitted here.

## Objects, domains, and boundaries

All towers associate right: `towerMinusOne n = n^(n^n)-1`, not `(n^n)^n-1`.
The reduced rule is literally `n^(n^ceil(log n/log 2))-1`, with real logarithms and
natural ceiling. No equivalence with `Nat.clog` is assumed. For a fixed rule `F`,
`generatedProduct F 0 = 2`; source `p₁` is `generatedPrime F 0`, and prefix index `k`
contains exactly `k+1` actual labels. `generatedProduct_eq_prod` proves this bridge.
The full-order targets compare with zero-indexed `Nat.nth Nat.Prime`, not just coverage.

`smallestPrimeNotDividing` quantifies over every absent prime; Lemma 2 has domain
**every** natural `n > 1`, with no squarefree or primorial assumption. The interval
claim instead uses the imported `primorialFirst k = ∏ i < k, Nat.nth Nat.Prime i`,
not the product of primes at most `k`. It concerns **all** primes `q ≤ p < 2q` for
the next prime `q`, not only `q`, and does not restrict all other prime factors.

`smallestPrimeAbove` uses strict `N < p`. `leastDivisorOverOne` minimizes over all
natural divisors greater than one, including composites. `minFac_is_leastDivisor`
proves this bridge for `a ≠ 1`; `towerMinusOne_gt_one` keeps Lemma 2's argument away
from `0,1` and makes natural subtraction exact. Totalized `minFac 0 = 2` but
`minFac 1 = 1`. The final smaller-exponent refinement `(N!)^(N!)-1` genuinely equals
`0` at `N = 0,1`; since all positive integers divide zero, its least divisor exceeding
one is `2`. `factorialRefinement_boundaries` proves these values and prime minima.
Including Lean's `0` is an explicit valid boundary extension if the source's naturals
start at `1`; no false use of the empty finite divisor set of zero is involved.

## Concrete proof route and still-unpaid bridges

Start with source Lemma 2 (`tower_leastFactor_is_smallest_absent`). Let `π` be the least
prime not dividing `n`, and let `r` be the product of its distinct prime factors.
The source argues `π ≤ r+1 ≤ n+1`. Every prime factor of `π-1` divides `n`, and its
power in `(π-1)` is bounded by its power in `r^n` using `p^n ≥ 2^n ≥ n+1 ≥ π`.
Formalize these valuation inequalities to prove `π-1 ∣ r^n`, hence `π-1 ∣ n^n`.
Fermat then gives `π ∣ n^(n^n)-1`, while every smaller prime divides `n` and cannot
divide that value. This proves the minimum, not just a witnessed divisor.

Only after that general lemma is proved should induction on the genuine product
orbit establish Theorem 1. Applied to `N!` it gives the factorial tower theorem;
the least-divisor component still uses the proved `minFac` bridge. The reduced rule
needs new exponent bounds from the literal ceiling, or a proved bridge to an integer
logarithm, rather than a definitional substitution. The full interval observation
requires its primorial-specific extension of the exponent argument. The last
`(N!)^(N!)-1` refinement is a distinct smaller-exponent theorem, not automatic from
the triple tower by replacing its exponent. These proofs all remain admitted.

## Related results and evidence limits

The source reports Pomerance's least-unused-prime divisor-of-`d+1` rule as covering
all primes and following prime order from source index `5` onward. Freshness is
required, and all divisors are allowed. It also reports Booker's existential
complementary-divisor choice-path coverage theorem. Neither statement proves
ordinary least-factor coverage or deterministic Chua coverage; existence of suitable
choices is not coverage by every path. The finite-seed ambiguity documented in
`EuclidMullin` is unchanged. Historical Euclid infinitude, reported results, and the
paper's computational-value rhetoric are not additional open conjectures.

All other named theorems below are completed support/boundary proofs. Existing focused
Lean 4.33.0-rc1 checks reported those supports free of transitive `sorryAx` and all six
source translations dependent on it; in-file axiom commands permit renewed inspection.
Finite modular checks of small inputs, initial prime lists, or factorial boundaries
are not universal proofs. In particular, agreement of an integer bit-length formula
with the real-log ceiling on tested inputs does not supply its missing Lean bridge.
-/

set_option autoImplicit false

namespace WooleyClaims

/-- Right-associated tower, with natural subtraction. Used on n > 1 in the lemma. -/
def towerMinusOne (n : ℕ) : ℕ := n ^ (n ^ n) - 1

/-- Literal real-log ceiling from the source's reduced-exponent observation after
Lemma 2, not an unproved replacement by `Nat.clog`. -/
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

/-- Source Theorem 1. The actual recursively generated prime at source index k+1
is the (k+1)-st smallest prime. -/
theorem superpowered_generator_in_prime_order :
    ∀ k : ℕ, generatedPrime towerMinusOne k = Nat.nth Nat.Prime k := by
  sorry

/-- Source Lemma 2. Domain n>1, no squarefree hypothesis.
The minimum prime divisor is the smallest prime absent from n's factors. -/
theorem tower_leastFactor_is_smallest_absent :
    ∀ n : ℕ, 1 < n →
      smallestPrimeNotDividing n (Nat.minFac (towerMinusOne n)) := by
  sorry

/-- Observation after Lemma 2: the same explicit seed and recurrence with the literal
ceil(log n/log 2) reduced exponent still give every prime IN ORDER. -/
theorem reduced_generator_in_prime_order :
    ∀ k : ℕ, generatedPrime reducedTowerMinusOne k = Nat.nth Nat.Prime k := by
  sorry

/-- Interval observation after Lemma 2. k≥1, n is the product of the first k primes,
and q is the next prime. ALL primes p with q≤p<2q divide the tower-minus-one value.
The actual `primorialFirst` definition is imported, not copied or identified by name alone. -/
theorem interval_primes_dvd_tower :
    ∀ k : ℕ, 1 ≤ k → ∀ p : ℕ, Nat.Prime p →
      Nat.nth Nat.Prime k ≤ p → p < 2 * Nat.nth Nat.Prime k →
        p ∣ towerMinusOne (Candidates.A137328Refutation.primorialFirst k) := by
  sorry

/-- Source Theorem 3. N>1; the factorial tower minimum is
both the smallest prime STRICTLY above N and the least divisor >1. -/
theorem factorial_tower_next_prime :
    ∀ N : ℕ, 1 < N →
      smallestPrimeAbove N (Nat.minFac (towerMinusOne (Nat.factorial N))) ∧
        leastDivisorOverOne (towerMinusOne (Nat.factorial N))
          (Nat.minFac (towerMinusOne (Nat.factorial N))) := by
  sorry

/-- Final affirmative reader exercise, credited to Booker and Granville.
The source says EVERY natural N; no N>1 restriction is silently added. At 0 and 1
the integer is 0 and 2 is genuinely its least divisor exceeding one, as proved above. -/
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
