import Sorry.NumberTheory.EuclidMullin

/-!
# Questions from Booker--Irvine, *The Euclid--Mullin graph*

Primary source: Andrew R. Booker and Sean A. Irvine, arXiv:1508.03039v2
(6 March 2016), especially Definitions 2.1 and 2.7, Lemma 2.2, Conjectures 2.6
and 2.17, Table 2.3, §3 Table 3.1, and the questions in §4. The available TeX,
including proofs and tables, was inventoried; external figure pixels and other versions
were not compared. Source-era expectations below are not a current-status survey.
The source assertions have admitted proof bodies; completed support proofs are separate.

## Arithmetic graph and counting conventions

A node of `G_n` is a positive natural number. An edge at `m` multiplies it by a prime
`p ∣ m+1`. `edgePath n P` retains the ordered labels, and `endpoint n P = n * P.prod`.
The empty path requires `n > 0`; `G_1` starts at level zero with `{1}`. `children` uses
distinct prime factors, not prime powers. Finite levels discard collisions, so
`levelCount` counts nodes, never paths. `mem_level_iff` proves agreement with genuine
length-indexed paths. The ordinary least-factor and rightmost largest-factor orbits
are imported/reused and proved to lie in their corresponding levels.

`primeTuple` means an ordered list of distinct primes. The source defines tuple
equivalence by congruences; Lemma 2.2 characterizes it by permutation plus equality of
positive legal-root sets `N(P)`. `equivalentTuples` uses that latter formulation. Its
CRT/congruence equivalence is source-proved but not yet a Lean bridge. An
`irreduciblePair` has a common actual root, equal total label product, and no equal
interior prefix products. `loopAt` also requires both paths at its specified root.
Ordered pairs count each unordered loop twice; this does not affect infinitude or
the even-modulus proportion. Common extensions are not new irreducible loops.

`multipleTripleCount` counts ordered multiple triples of modulus strictly `< X`.
`irreducibleModulusCount` counts distinct positive moduli `≤ X`, whereas
`irreduciblePairCount` counts ordered pairs `≤ X`. Their finite enumeration bounds
are mathematically sufficient because entries and tuple length are bounded by the
positive prime product, but enumeration-completeness lemmas remain to be proved.
Do not identify the source's final pair-count question with its displayed distinct-
modulus conjecture (4.2). Asymptotic constants are fixed, positive, and independent
of the real cutoff. Finite totalizations of division/logarithms do not affect limits
at infinity. Level asymptotics instead use a natural-number level parameter.

## Distinct claims and interpretations

`graph_contains_every_prime` allows a different root-1 path for each prime. It does
not supply a single infinite covering path, settle the finite-seed interpretation
in `EuclidMullin`, or prove deterministic least-factor coverage. For a seed `P` with
product `S`, a covering ordinary path supplies only primes outside `P` as edges in
`G_S`; seed primes divide every reachable node and never its successor. Also `S`
need not be reachable in `G_1`. No converse or empty-seed strengthening is implicit.

`rightmost_branch_equidistribution` concerns prefix **nodes** on the one largest-factor
branch, modulo the single fixed modulus `115908845`, not density of its prime labels.
The four classes `30432518, 43262953, 74975328, 87805763` would jointly have frequency
`4/φ(115908845) = 1/19008000`; this is a specialization, not a separate admission.
The full table target requires infinitely many distinct reachable nodes in each of
42 progressions under 18 moduli, not repeated visits to a witness root.

The source calls the successive-level ratio and the additive logarithmic-error formula
equivalent. They are retained as separate admissions: cumulative logarithmic growth
alone need not control successive ratios, so no reverse implication is asserted.
Unbounded level size is a weaker open subproblem, not automatic from graph infinitude.
One-child chains allow a proper prime power as successor; prime-successor chains are
stronger. Finite chain length counts edges, with the last endpoint unrestricted.
The no-eventually-prime-successor assertion is the source's tentative numerical
expectation about every actual infinite root path, not a consequence of long chains.

The §3 bounds add the source-reported known totals through levels 17 and 16
(`3357759`, `807458`) to the expected unseen bounds (`1000000`, `50000`). The resulting
admitted total bounds are not certificates of the partial computation. Likewise
uniqueness strictly below level 21 remains admitted; Theorem 1.1's explicit level-21
collisions are resolved source results whose large prime certificates are not encoded.

## Source questions deliberately left without an asserted answer

The §2.4 “one out of every million” graph-node estimate specifies no exhaustion or
probability measure. §3 “fewer still” unseen nodes coprime to `5,13` gives no numerical
bound, and “unlikely” gives no lower-loop probability. In §4 the longest-chain scale
“as large as about `sqrt(k log k/log 2)`” specifies neither a maximum nor a limit;
“typical” node and independent random variables describe an auxiliary model, not
the deterministic graph. These cannot be assigned invented quantitative theorem types.

`graphIsPlanar` records an affirmative plane-drawing proposition with simple continuous
arcs, not a theorem of either polarity or a straight-line drawing requirement. The
modulo-6 side question asks whether divisibility of the modulus by `6` is necessary
for progressions producing nonplanar `G_n`; neither polarity nor a normalized domain
of all such progressions is supplied. The growth of the number of irreducible *pairs*
is also asked without a formula. None is answered by choosing a convenient assertion.

## Available support and next proof steps

The proofs below provide path/append/endpoint bridges, actual-orbit level membership,
positive level counts, safe largest-factor use, and the literal table size.
`EuclidMullinGraphSupport` further proves label primality, root coprimality, no repetition,
equal-endpoint permutation and depth, seed-prime exclusion, and disjoint levels.
Those completed facts do not imply equality of whole legal-root sets or uniqueness
of ordered paths. Next prove the Lemma 2.2 CRT converse, bounded enumeration
completeness, and ordered/unordered counting correspondences without using the
admitted asymptotic or coverage targets. Source arithmetic support for Lemma 2.14
cites Booker--Browning, *Square-free values of reducible polynomials*,
arXiv:1511.00601; that citation is a lead, not a proof supplied here.

Existing focused Lean 4.33.0-rc1 checks separated completed support dependencies
from `sorryAx` admissions. Bounded arithmetic checks of early levels, small tuple
pairs, or individual table-root witnesses do not prove root-1 reachability of those
witnesses, universal coverage, infinitude, or asymptotics. The in-file axiom commands
permit renewed dependency inspection; this documentation adds no proof certificates.
-/

set_option autoImplicit false

namespace EuclidMullinGraphClaims

open Filter
open scoped Topology

/-- Legal finite edge-prime lists in the actual graph `G_n`. -/
def edgePath : ℕ → List ℕ → Prop
  | n, [] => 0 < n
  | n, p :: ps => Nat.Prime p ∧ p ∣ n + 1 ∧ edgePath (n * p) ps

/-- The endpoint after following the edge labels in `P` from root `n`. -/
def endpoint (n : ℕ) (P : List ℕ) : ℕ := n * P.prod

/-- Reachability in `G_n`, including the length-zero path. -/
def reachable (n m : ℕ) : Prop :=
  ∃ P : List ℕ, edgePath n P ∧ endpoint n P = m

/-- Children are multiplied by distinct prime divisors, not prime powers. -/
def children (n : ℕ) : Finset ℕ :=
  (n + 1).primeFactors.image (fun p => n * p)

/-- Exact finite level sets of `G_1`, with collisions identified. -/
def level : ℕ → Finset ℕ
  | 0 => {1}
  | k + 1 => (level k).biUnion children

/-- Source `X_k`: distinct nodes, not the number of edge paths. -/
def levelCount (k : ℕ) : ℕ := (level k).card

/-- Section 3, the two numerical expectations after Table 3.1. Summing the
source-reported computed node counts gives 3,357,759 through level 17 and
807,458 through level 16; adding the expected at most 1,000,000 and 50,000
unseen nodes gives these actual total-level bounds. This is a derived restatement,
not a certification of the source's partial computation. The qualitative
"fewer still" coprimality clause supplies no additional numerical bound. -/
theorem computed_level_count_upper_bounds :
    (Finset.range 18).sum levelCount ≤ 4357759 ∧
      (Finset.range 17).sum levelCount ≤ 857458 := by
  sorry

/-- Source `P ∈ 𝒫_k`: an ordered tuple of pairwise distinct primes. -/
def primeTuple (P : List ℕ) : Prop := P.Nodup ∧ ∀ p ∈ P, Nat.Prime p

/-- Equality of the actual positive root sets `N(P)` and `N(Q)`, together with
being permutations. Source Lemma 2.2 proves this equivalent to its congruence definition. -/
def equivalentTuples (P Q : List ℕ) : Prop :=
  P.Perm Q ∧ ∀ n : ℕ, 0 < n → (edgePath n P ↔ edgePath n Q)

/-- A tuple has multiplicity greater than one if it has a distinct equivalent tuple. -/
def multipleTuple (P : List ℕ) : Prop :=
  primeTuple P ∧ ∃ Q : List ℕ, primeTuple Q ∧ Q ≠ P ∧ equivalentTuples P Q

/-- Irreducible pairs: the two legal paths meet only at their endpoints.
The positive root witness is actual graph data, not a dummy equivalence predicate. -/
def irreduciblePair (P Q : List ℕ) : Prop :=
  primeTuple P ∧ primeTuple Q ∧ P ≠ Q ∧ P.Perm Q ∧
    (∃ n : ℕ, 0 < n ∧ edgePath n P ∧ edgePath n Q) ∧
    ∀ i : ℕ, 0 < i → i < P.length → (P.take i).prod ≠ (Q.take i).prod

/-- An actual loop based at `n`, represented by its two ordered edge paths.
Reversing the pair represents the same geometric loop twice, a finite redundancy
irrelevant to infinitude and the even-modulus proportion below. -/
def loopAt (n : ℕ) (P Q : List ℕ) : Prop :=
  irreduciblePair P Q ∧ edgePath n P ∧ edgePath n Q

/-- Finite enumeration of length `k` prime lists with entries strictly below `B`.
A modulus bounded by `X` bounds every prime entry by `X`. -/
def boundedPrimeLists : ℕ → ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | k + 1, B => ((Finset.range B).filter Nat.Prime).biUnion
      (fun p => (boundedPrimeLists k B).image (List.cons p))

/-- Actual number of multiple ordered triples with modulus strictly less than `X`.
The ceiling-plus-one bound loses no prime tuple of positive modulus `< X`. -/
noncomputable def multipleTripleCount (X : ℝ) : ℕ := by
  classical
  exact ((boundedPrimeLists 3 (⌈X⌉₊ + 1)).filter
    (fun P => multipleTuple P ∧ (P.prod : ℝ) < X)).card

/-- The cubic-family conjecture motivating the multiple-triple conjecture (§2.1.2). -/
theorem infinitely_many_simultaneous_prime_values :
    Set.Infinite {x : ℕ | 0 < x ∧ Nat.Prime (x ^ 2 + x + 1) ∧
      Nat.Prime (x ^ 2 + 1) ∧ Nat.Prime (x ^ 3 + x ^ 2 + 2 * x + 1)} := by
  sorry

/-- Source Conjecture 2.6: infinitely many multiple ordered prime triples. -/
theorem infinitely_many_multiple_triples :
    Set.Infinite {P : List ℕ | P.length = 3 ∧ multipleTuple P} := by
  sorry

/-- The more precise expectation immediately after Conjecture 2.6. `c` is fixed,
positive and independent of the real cutoff `X`; the limit is a ratio equality. -/
theorem multiple_triples_asymptotic :
    ∃ c : ℝ, 0 < c ∧ Tendsto
      (fun X : ℝ => (multipleTripleCount X : ℝ) /
        (Real.rpow X (1 / 7 : ℝ) / (Real.log X) ^ 3)) atTop (𝓝 c) := by
  sorry

/-- §1 after Theorem 1.1: below level 21 every endpoint has a unique root path. -/
theorem unique_paths_below_level_twenty_one :
    ∀ (P Q : List ℕ), edgePath 1 P → edgePath 1 Q →
      P.length < 21 → endpoint 1 P = endpoint 1 Q → P = Q := by
  sorry

/-- The graph-edge coverage question (§1 and §4 bullet 1), which the authors expect
to have a positive answer. This is not coverage by one fixed path. -/
theorem graph_contains_every_prime :
    ∀ p : ℕ, Nat.Prime p → ∃ n : ℕ, reachable 1 n ∧ p ∣ n + 1 := by
  sorry

/-- Conjecture 2.17: infinitely many genuine irreducible loops in `G_1`. -/
theorem infinitely_many_loops :
    Set.Infinite {L : ℕ × List ℕ × List ℕ |
      reachable 1 L.1 ∧ loopAt L.1 L.2.1 L.2.2} := by
  sorry

/-- Largest prime factor, totalized to zero at 0 and 1. The rightmost orbit below
starts at one and applies this only to a number greater than one. -/
def largestPrimeFactor (N : ℕ) : ℕ := N.primeFactors.sup id

/-- Prefix nodes of the actual rightmost (largest-factor) branch, source index 0 = 1. -/
def rightmostNode : ℕ → ℕ
  | 0 => 1
  | k + 1 => rightmostNode k * largestPrimeFactor (rightmostNode k + 1)

/-- Number of prefix nodes among indices `0,…,K-1` in one residue class. -/
def rightmostResidueCount (K a M : ℕ) : ℕ :=
  ((Finset.range K).filter (fun k => rightmostNode k % M = a)).card

/-- §2.4 heuristic: all invertible residue classes for this fixed modulus have
equal limiting frequency along the rightmost branch. -/
theorem rightmost_branch_equidistribution :
    ∀ a : ℕ, a < 115908845 → Nat.Coprime a 115908845 → Tendsto
      (fun K : ℕ => (rightmostResidueCount K a 115908845 : ℝ) / (K : ℝ))
      atTop (𝓝 (1 / (Nat.totient 115908845 : ℝ))) := by
  sorry

/-- The 42 arithmetic progressions in Table 2.3 (stored by their 18 moduli). -/
def tableProgressions : List (ℕ × List ℕ) :=
  [(2813785, [1125513, 1861426]),
   (29541655, [2913109, 19876614]),
   (32972095, [45473, 14501753, 15173846, 15665474]),
   (51254005, [29374824, 37354844]),
   (115908845, [30432518, 43262953, 74975328, 87805763]),
   (123412423, [114015537]),
   (155186405, [92870549]),
   (179491195, [106001778, 120823468, 140339224, 145796156]),
   (183631045, [16718992, 26947777, 40801752, 51030537]),
   (241819435, [31106978, 108457851]),
   (274715155, [161397329, 273388114]),
   (405125435, [26064013, 332551556]),
   (451629145, [16717776, 363759119]),
   (471892265, [331562178, 399028904]),
   (714350695, [171690041, 516232304]),
   (782534665, [504298018, 599617009]),
   (805149301, [159790883, 664072158]),
   (863399185, [132876677, 201396989])]

/-- §2.4 after Table 2.3: every listed progression is met by infinitely many
DISTINCT nodes of `G_1`, not merely infinitely many visits to a single node. -/
theorem table_progressions_met_infinitely_often :
    ∀ row ∈ tableProgressions, ∀ a ∈ row.2,
      Set.Infinite {n : ℕ | reachable 1 n ∧ n % row.1 = a} := by
  sorry

/-- §4 bullet 2: the conjectured successive-level ratio, not a bound on paths. -/
theorem level_count_ratio_asymptotic :
    Tendsto (fun k : ℕ =>
      (levelCount (k + 1) : ℝ) / (levelCount k : ℝ) / Real.sqrt (2 * (k : ℝ)))
      atTop (𝓝 1) := by
  sorry

/-- The separate logarithmic formulation printed in §4 bullet 2. The source calls
it equivalent to the ratio claim; no reverse implication is asserted here. -/
theorem log_level_count_asymptotic :
    Tendsto (fun k : ℕ =>
      2 * Real.log (levelCount k : ℝ) / (k : ℝ) -
        Real.log (2 * (k : ℝ) / Real.exp 1)) atTop (𝓝 0) := by
  sorry

/-- §4 bullet 2, a weaker explicitly open subproblem: `X_k` is unbounded. -/
theorem level_counts_unbounded :
    ∀ B : ℕ, ∃ k : ℕ, B < levelCount k := by
  sorry

/-- A finite chain of `length` edges whose initial nodes each have one child.
The last endpoint is not required to have one child. -/
def oneChildChain (n length : ℕ) : Prop :=
  ∃ nodes : ℕ → ℕ, nodes 0 = n ∧
    ∀ i : ℕ, i < length → children (nodes i) = {nodes (i + 1)}

/-- §4 bullet 3 heading: arbitrarily long one-child chains in the actual graph. -/
theorem arbitrarily_long_one_child_chains :
    ∀ length : ℕ, ∃ n : ℕ, reachable 1 n ∧ oneChildChain n length := by
  sorry

/-- The stronger prime-successor chains explicitly asked about in the same bullet.
Primality is stronger than having one distinct prime divisor (prime powers also
have one distinct divisor), so the two source wordings are kept separate. -/
def primeSuccessorChain (n length : ℕ) : Prop :=
  ∃ nodes : ℕ → ℕ, nodes 0 = n ∧ ∀ i : ℕ, i < length →
    Nat.Prime (nodes i + 1) ∧ nodes (i + 1) = nodes i * (nodes i + 1)

theorem arbitrarily_long_prime_successor_chains :
    ∀ length : ℕ, ∃ n : ℕ, reachable 1 n ∧ primeSuccessorChain n length := by
  sorry

/-- The pathology discussed in §4 bullet 3 does not occur over the integers:
no actual infinite path has prime `n+1` at every sufficiently late node.
This is a separate, less explicit numerical expectation, not implied by long chains. -/
theorem no_eventually_prime_successor_path :
    ∀ nodes : ℕ → ℕ, nodes 0 = 1 →
      (∀ k : ℕ, ∃ p : ℕ, Nat.Prime p ∧ p ∣ nodes k + 1 ∧
        nodes (k + 1) = nodes k * p) →
      ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ¬ Nat.Prime (nodes k + 1) := by
  sorry

/-- Distinct integer moduli at most the real cutoff `X` admitting any irreducible
pair. Source (4.2) counts MODULI, not pairs, despite the question's heading. -/
noncomputable def irreducibleModulusCount (X : ℝ) : ℕ := by
  classical
  exact ((Finset.range (⌊X⌋₊ + 1)).filter
    (fun m => 0 < m ∧ ∃ P Q : List ℕ, irreduciblePair P Q ∧ P.prod = m)).card

/-- §4 final bullet expectation: the modulus count is asymptotic to `c X^(5/8)`.
The constant is positive, fixed, and independent of `X`. -/
theorem irreducible_moduli_asymptotic :
    ∃ c : ℝ, 0 < c ∧ Tendsto
      (fun X : ℝ => (irreducibleModulusCount X : ℝ) /
        Real.rpow X (5 / 8 : ℝ)) atTop (𝓝 c) := by
  sorry

/-- Enumeration of all prime tuples whose modulus can be at most `X`.
Every entry is at most `X`, and a prime tuple has length at most its product. -/
def boundedAllPrimeLists (B : ℕ) : Finset (List ℕ) :=
  (Finset.range B).biUnion (fun k => boundedPrimeLists k B)

/-- Ordered irreducible pair count. `evenOnly` restricts to even modulus.
Counting both orders multiplies numerator and denominator by the same factor two. -/
noncomputable def irreduciblePairCount (X : ℝ) (evenOnly : Bool) : ℕ := by
  classical
  let T := boundedAllPrimeLists (⌊X⌋₊ + 1)
  exact ((T ×ˢ T).filter (fun pair => irreduciblePair pair.1 pair.2 ∧
    (pair.1.prod : ℝ) ≤ X ∧ (evenOnly = false ∨ Even pair.1.prod))).card

/-- §4 final sentence: almost all irreducible pairs, counted by modulus cutoff,
have even modulus. This counts pairs, unlike `irreducible_moduli_asymptotic`. -/
theorem almost_all_irreducible_pairs_even :
    Tendsto (fun X : ℝ => (irreduciblePairCount X true : ℝ) /
      (irreduciblePairCount X false : ℝ)) atTop (𝓝 1) := by
  sorry

/-! ## The planarity question (no asserted answer)

The source asks whether `G_1` is planar, without preferring a polarity. The
following is the actual affirmative proposition, NOT an admitted theorem that it
holds. Neither its truth nor its negation is asserted here. -/

/-- Reachable directed edges of `G_1`, canonically oriented from smaller to larger. -/
def graphEdge (u v : ℕ) : Prop :=
  reachable 1 u ∧ ∃ p : ℕ, Nat.Prime p ∧ p ∣ u + 1 ∧ v = u * p

/-- Ordinary planar drawing by simple continuous arcs. Intersections are allowed
only at shared vertex endpoints. No assumption of straight-line edges or a
uniform separation of infinitely many vertices is imposed. -/
def graphIsPlanar : Prop :=
  ∃ (vertex : ℕ → ℝ × ℝ) (arc : ℕ → ℕ → ℝ → ℝ × ℝ),
    Set.InjOn vertex {n | reachable 1 n} ∧
    (∀ u v : ℕ, graphEdge u v →
      ContinuousOn (arc u v) (Set.Icc 0 1) ∧
      Set.InjOn (arc u v) (Set.Icc 0 1) ∧
      arc u v 0 = vertex u ∧ arc u v 1 = vertex v ∧
      ∀ n : ℕ, reachable 1 n → ∀ t : ℝ, 0 < t → t < 1 →
        arc u v t ≠ vertex n) ∧
    ∀ u v x y : ℕ, graphEdge u v → graphEdge x y → (u, v) ≠ (x, y) →
      ∀ s t : ℝ, s ∈ Set.Icc 0 1 → t ∈ Set.Icc 0 1 →
        arc u v s = arc x y t →
          (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1)

/-! ## Kernel-checked support and explicit object bridges -/

theorem reachable_self (n : ℕ) (hn : 0 < n) : reachable n n := by
  exact ⟨[], hn, by simp [endpoint]⟩

theorem endpoint_cons (n p : ℕ) (P : List ℕ) :
    endpoint n (p :: P) = endpoint (n * p) P := by
  simp [endpoint, Nat.mul_assoc]

theorem edgePath_pos (n : ℕ) (P : List ℕ) (h : edgePath n P) : 0 < n := by
  induction P generalizing n with
  | nil => exact h
  | cons p ps ih =>
      have := ih (n * p) h.2.2
      exact Nat.pos_of_mul_pos_right this

theorem edgePath_endpoint_pos (n : ℕ) (P : List ℕ) (h : edgePath n P) :
    0 < endpoint n P := by
  induction P generalizing n with
  | nil => simpa [endpoint, edgePath] using h
  | cons p ps ih =>
      rw [endpoint_cons]
      exact ih (n * p) h.2.2

theorem endpoint_append (n : ℕ) (P Q : List ℕ) :
    endpoint n (P ++ Q) = endpoint (endpoint n P) Q := by
  simp [endpoint, List.prod_append, Nat.mul_assoc]

theorem edgePath_append (n : ℕ) (P Q : List ℕ) :
    edgePath n (P ++ Q) ↔ edgePath n P ∧ edgePath (endpoint n P) Q := by
  induction P generalizing n with
  | nil =>
      simp only [List.nil_append, edgePath, endpoint, List.prod_nil, Nat.mul_one]
      exact ⟨fun h => ⟨edgePath_pos n Q h, h⟩, fun h => h.2⟩
  | cons p ps ih =>
      simp only [List.cons_append, edgePath, endpoint_cons, ih]
      tauto

/-- Exact semantic bridge from finite level construction to prime-edge paths. -/
theorem mem_level_iff (k m : ℕ) :
    m ∈ level k ↔ ∃ P : List ℕ, P.length = k ∧ edgePath 1 P ∧ endpoint 1 P = m := by
  induction k generalizing m with
  | zero =>
      simp only [level, Finset.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨[], rfl, by change 0 < 1; omega, by simp [endpoint]⟩
      · rintro ⟨P, hlen, _, hend⟩
        have : P = [] := List.length_eq_zero_iff.mp hlen
        subst P
        simpa [endpoint] using hend.symm
  | succ k ih =>
      constructor
      · intro h
        obtain ⟨n, hn, hm⟩ := Finset.mem_biUnion.mp h
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
        obtain ⟨P, hlen, hpath, hend⟩ := (ih n).mp hn
        have hp' := Nat.mem_primeFactors.mp hp
        refine ⟨P ++ [p], by simp [hlen], ?_, ?_⟩
        · apply (edgePath_append 1 P [p]).mpr
          refine ⟨hpath, ?_⟩
          rw [hend]
          exact ⟨hp'.1, hp'.2.1, Nat.mul_pos (by rw [← hend]; exact edgePath_endpoint_pos _ _ hpath) hp'.1.pos⟩
        · rw [endpoint_append, hend]
          simp [endpoint]
      · rintro ⟨P, hlen, hpath, hend⟩
        obtain hnil | ⟨Q, p, rfl⟩ := List.eq_nil_or_concat P
        · simp [hnil] at hlen
        · rw [List.concat_eq_append] at hlen hpath hend
          obtain ⟨hQ, hp⟩ := (edgePath_append 1 Q [p]).mp hpath
          have hQlen : Q.length = k := by simpa using hlen
          have hn := (ih (endpoint 1 Q)).mpr ⟨Q, hQlen, hQ, rfl⟩
          apply Finset.mem_biUnion.mpr
          refine ⟨endpoint 1 Q, hn, ?_⟩
          rw [← hend, endpoint_append]
          apply Finset.mem_image.mpr
          exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp.1, hp.2.1, by omega⟩,
            by simp [endpoint]⟩

/-- The imported ordinary least-factor orbit is a genuine path in the graph. -/
theorem ordinaryProduct_mem_level (k : ℕ) :
    EuclidMullinClaims.ordinaryProduct k ∈ level k := by
  induction k with
  | zero => simp [EuclidMullinClaims.ordinaryProduct, level]
  | succ k ih =>
      apply Finset.mem_biUnion.mpr
      refine ⟨EuclidMullinClaims.ordinaryProduct k, ih, ?_⟩
      apply Finset.mem_image.mpr
      refine ⟨EuclidMullinClaims.euclidMullin k, ?_, ?_⟩
      · exact Nat.mem_primeFactors.mpr
          ⟨EuclidMullinClaims.euclidMullin_prime k,
            EuclidMullinClaims.euclidMullin_dvd k, by omega⟩
      · exact (EuclidMullinClaims.ordinaryProduct_succ k).symm

/-- The maximum factor is prime and divides its argument away from 0 and 1. -/
theorem largestPrimeFactor_spec (N : ℕ) (hN : 1 < N) :
    Nat.Prime (largestPrimeFactor N) ∧ largestPrimeFactor N ∣ N := by
  obtain ⟨p, hp, heq⟩ := Finset.exists_mem_eq_sup N.primeFactors
    (Nat.nonempty_primeFactors.mpr hN) id
  change Nat.Prime (N.primeFactors.sup id) ∧ N.primeFactors.sup id ∣ N
  rw [heq]
  exact ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp⟩

theorem rightmostNode_pos : ∀ k : ℕ, 0 < rightmostNode k
  | 0 => by simp [rightmostNode]
  | k + 1 => by
      rw [rightmostNode]
      exact Nat.mul_pos (rightmostNode_pos k)
        (largestPrimeFactor_spec _ (by have := rightmostNode_pos k; omega)).1.pos

theorem rightmostNode_mem_level (k : ℕ) : rightmostNode k ∈ level k := by
  induction k with
  | zero => simp [rightmostNode, level]
  | succ k ih =>
      apply Finset.mem_biUnion.mpr
      refine ⟨rightmostNode k, ih, ?_⟩
      apply Finset.mem_image.mpr
      have hp := largestPrimeFactor_spec (rightmostNode k + 1)
        (by have := rightmostNode_pos k; omega)
      exact ⟨largestPrimeFactor (rightmostNode k + 1),
        Nat.mem_primeFactors.mpr ⟨hp.1, hp.2, by omega⟩, rfl⟩

theorem levelCount_pos (k : ℕ) : 0 < levelCount k := by
  exact Finset.card_pos.mpr ⟨_, ordinaryProduct_mem_level k⟩

/-- The literal transcription has 18 moduli and 42 residue progressions. -/
theorem table_progression_counts :
    tableProgressions.length = 18 ∧ (tableProgressions.map (fun row => row.2.length)).sum = 42 := by
  decide

#print axioms edgePath_endpoint_pos
#print axioms endpoint_append
#print axioms edgePath_append
#print axioms ordinaryProduct_mem_level
#print axioms largestPrimeFactor_spec
#print axioms rightmostNode_pos
#print axioms rightmostNode_mem_level
#print axioms levelCount_pos
#print axioms table_progression_counts

#print axioms reachable_self
#print axioms endpoint_cons
#print axioms edgePath_pos
#print axioms mem_level_iff
#print axioms computed_level_count_upper_bounds
#print axioms infinitely_many_simultaneous_prime_values
#print axioms infinitely_many_multiple_triples
#print axioms multiple_triples_asymptotic
#print axioms unique_paths_below_level_twenty_one
#print axioms graph_contains_every_prime
#print axioms infinitely_many_loops
#print axioms rightmost_branch_equidistribution
#print axioms table_progressions_met_infinitely_often
#print axioms level_count_ratio_asymptotic
#print axioms log_level_count_asymptotic
#print axioms level_counts_unbounded
#print axioms arbitrarily_long_one_child_chains
#print axioms arbitrarily_long_prime_successor_chains
#print axioms no_eventually_prime_successor_path
#print axioms irreducible_moduli_asymptotic
#print axioms almost_all_irreducible_pairs_even

end EuclidMullinGraphClaims
