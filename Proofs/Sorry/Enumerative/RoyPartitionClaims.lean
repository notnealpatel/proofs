import Mathlib

/-!
Power-partition cutoffs and Roy's literal multiplicativity tables.

Source: Arindam Roy, Log-concavity And The Multiplicative Properties of
Restricted Partition Functions, https://arxiv.org/abs/2404.03153v4,
10 May 2025. Locators below refer to paper.tex in that version. Roy is its
sole active author; an older Benfield attribution does not identify v4.
The later journal DOI 10.1007/s00026-026-00847-5 was not inspected. Source-local
“conjectural” or “resolved” status below is not a current-literature survey.

Objects and implemented assertions:
* `powerPartitionCount k n` counts unordered, uncoloured partitions into
  positive kth powers, with unrestricted multiplicities. The exponent is a
  parameter, not a colour. `maryPartitionCount m n` instead permits m^e for
  e ≥ 0. Both include the unique empty partition at n = 0. The restricted
  finset bridges, positivity, zero/one values, and ordinary k = 1 specialization
  are proved independently of the conjectures. The m-ary family is already
  present as `BirchErdosQaryPartition.qary`; equality of implementations would
  still require a bridge, not a new definition of its count.
* Conjecture labelled `p^k(n)_conj`, lines 466–484, Table 2: on positive
  sizes m ≤ n, classify the square-partition product against the count at
  m+n. `squareTableClaim` retains every equality and strict-failure row;
  trichotomy gives strict success for all remaining pairs. Failures for
  m = 1,2,3 are infinite complement rows, not finite exceptions. Entries
  outside the table header remain in the raw rows, then the header is imposed.
  `square_table_conjecture` is admitted, not a proof of any infinite row.
* Lines 486–499, Table 3: the least natural cutoff N for weak neighbour
  log-concavity at EVERY n > N is conjectured to be 1041, 15655, 637854,
  2507860, 35577568 for exponents 2,…,6. This is `powerPartition_minimalCutoffs`,
  also admitted. Its strict-after convention is not an inclusive-center
  convention: prove the full tail and failure at N to establish leastness.
  The prose's “smallest index for which ... fails” cannot mean first failure.
  Although it says k ≤ 6, only k = 2,…,6 occur in the table; do not add k = 0,1.
  OEIS A346160/internal revision #55 (5 April 2024) lists
  0,25,1041,15655,637854,2507860,35577568 with offset 0,2. Its examples use
  inconsistent/off-by-one bounds; the primary paper's n > N convention controls.
* Conjecture labelled `m-ary partition`, lines 558–602, Table 4: bases 2,…,5,
  positive α ≤ β, again an exhaustive sign classification. `maryTableClaim`
  is only a proposition, never an admitted true theorem. The proof
  `not_maryTableClaim` uses b²(1)^2 = 1 < b²(2), since 2 has partitions 1+1
  and 2, but the binary α = 1 failure cell is empty. Thus the literal table
  is false. Its (α,β) = (8,7) equality and (5,4) failure for base 3 violate
  the header and must not be silently sorted. The base-5 rectangle also
  wrongly includes (7,7): b⁵(7)^2 = 4 > 3 = b⁵(14), while genuine equality
  (6,9) is omitted. Commented-out alternative rows are not active conjectures.

Other source assertions and blockers (not silently discarded or formalized):
* Questions 1 and 2, lines 617–624, ask respectively for a sequence neither
  eventually log-concave nor eventually log-convex satisfying Condition 1
  and deficient, or Condition 2 and abundant. For positive real x, the
  conditions at lines 69–72 and 204–207 are respectively
  ∃ k ≥ 0, x_(N+k)^(N+k+1) ≥ x_(N+k+1)^(N+k), and the reversed ≤ comparison.
  Their original theorems take N ≥ 0 and N > 0 respectively. Abundance means
  x_m*x_n ≥ x_(m+n), deficiency the reversed ≤, in a sorted eventual quadrant
  n ≥ m ≥ n0 with a finite-exception allowance whose scope is unclear.
  The final questions do not quantify N or specify whether abundance/deficiency
  means an eventual quadrant or a fixed domain with finite pair exceptions.
  Their normalized-root reading requires N+k > 0; at zero they merely say
  x_0 ≥ 1 or x_0 ≤ 1. Detached existential adjacent comparisons are too weak
  to resolve the intended questions. No canonical theorem type is supplied.
* Lines 442–445 ask for least eventual-LC cutoffs for power, fractional and
  multiset partitions; this prose uses n ≥ N, unlike Table 3. For fractional
  coefficients, lines 502–508 print Σ p_α(n)q^n = (q;q)_∞^α (positive power),
  claim a result for real α, then use positivity/α > 0. The reciprocal/sign
  convention and domain require the cited Iskander–Jain–Talvola primary,
  Exact formulae for the fractional partition functions (Research in Number
  Theory 6, article 20, 2020), before defining a positive counting sequence.
  For the multiset family, lines 511–518 use the first k entries of a
  nondecreasing sequence A = {a_i} and import Gajdzica's Theorem 1.1 hypotheses;
  recover those and decide how repeated denominations encode colours.
* Lines 554–557 suggest all-base m-ary abundance, congruences below the base,
  finitely many equalities/no failures above it, and a regular m ≥ 6 pattern.
  This is not a precise formula and conflicts literally with failures already
  printed for bases 2,3 above the base. Disabled candidate formulas do not fix it.
* Line 626 asks to categorize the “seventh type”: neither eventual log shape,
  neither Condition 1/2, neither abundant nor deficient. Existence is asserted,
  not asked; the missing conventions above still block a classification type.
* Historical ordinary p log-concavity, lines 48–51, is Chen's resolved
  conjecture for n > 25, proved by DeSalvo–Pak, not n ≥ 25. The correct tail
  is exposed in `PartitionLogConcavityChecks` through the separately admitted
  ordinary exception classification. Lines 260–264 report the k-coloured
  Chern–Fu–Tang conjecture proved by Bringmann–Kane–Rolen–Tripp and the plane
  partition Heim–Neuhauser–Tröger conjecture proved by Ono–Pujahari–Rolen;
  neither passage supplies the full hypotheses or thresholds to transcribe.
* The necessity questions at lines 226,243 are answered “no” by the following
  periodic/Fibonacci examples, not left open. The period-four sequence is
  abundant and its reciprocal deficient; final prose reverses this direction.
  F_0 = 0 violates positive-real hypotheses and makes its reciprocal undefined.
  Such examples cannot repair the final questions without an explicit domain.
  The abundance results at lines 460–464,506–508,516–518 are claimed theorems,
  not additional conjectures. A bibliography title is not a statement.

Next proof obligations are a verified enumeration/generating-function bridge
for the actual cardinalities, rigorous infinite tails plus leastness witnesses,
and full-domain sign classifications, not just listed table equalities.
Finite exact experiments gave agreement with the square classifier through
250 and tested cutoff windows; they prove no universal tail. The literal
m-ary refutation above, unlike those experiments, has a Lean proof independent
of the two admissions. No compiler or axiom audit is established by this doc.
-/

set_option autoImplicit false

namespace Sorry.Enumerative.RoyPartitionClaims

/-- A part is a perfect `k`th power of a *positive* integer.
Exponent `k` is fixed, not counted; repeated equal parts are not coloured. -/
def IsPositiveKthPower (k a : ℕ) : Prop := ∃ j : ℕ, 0 < j ∧ a = j ^ k

/-- The actual finite class of power partitions of the integer `n`.
The multiset in `Nat.Partition n` identifies reorderings, permits multiplicities,
excludes zero parts, and has sum `n`. At `n = 0` it includes the empty partition. -/
abbrev PowerPartitions (k n : ℕ) :=
  {p : Nat.Partition n // ∀ a ∈ p.parts, IsPositiveKthPower k a}

noncomputable instance powerPartitionsFintype (k n : ℕ) : Fintype (PowerPartitions k n) := by
  classical
  unfold PowerPartitions
  infer_instance

/-- `p^k(n)` in the source. No recurrence is substituted for this cardinality. -/
noncomputable def powerPartitionCount (k n : ℕ) : ℕ := Fintype.card (PowerPartitions k n)

/-- A part is a nonnegative integral power of `m`, including `m^0 = 1`.
The source m-ary claims below use only `2 ≤ m ≤ 5`. -/
def IsMaryPower (m a : ℕ) : Prop := ∃ e : ℕ, a = m ^ e

/-- The actual finite class of m-ary partitions. This is the same mathematical
class as the existing `BirchErdosQaryPartition.qary` filter, not coloured partitions. -/
abbrev MaryPartitions (m n : ℕ) :=
  {p : Nat.Partition n // ∀ a ∈ p.parts, IsMaryPower m a}

noncomputable instance maryPartitionsFintype (m n : ℕ) : Fintype (MaryPartitions m n) := by
  classical
  unfold MaryPartitions
  infer_instance

noncomputable def maryPartitionCount (m n : ℕ) : ℕ := Fintype.card (MaryPartitions m n)

/-- Semantic bridge to mathlib's restricted-partition API, not a recurrence. -/
theorem powerPartitionCount_eq_restricted_card (k n : ℕ) :
    powerPartitionCount k n =
      (by classical exact Nat.Partition.restricted n (IsPositiveKthPower k) :
        Finset (Nat.Partition n)).card := by
  classical
  exact Fintype.card_subtype _

theorem maryPartitionCount_eq_restricted_card (m n : ℕ) :
    maryPartitionCount m n =
      (by classical exact Nat.Partition.restricted n (IsMaryPower m) :
        Finset (Nat.Partition n)).card := by
  classical
  exact Fintype.card_subtype _

/-- The all-ones partition, giving a witness at every size (including zero). -/
def onesPartition (n : ℕ) : Nat.Partition n where
  parts := Multiset.replicate n 1
  parts_pos := by
    intro i hi
    obtain ⟨_, rfl⟩ := Multiset.mem_replicate.mp hi
    decide
  parts_sum := by simp

theorem powerPartitions_nonempty (k n : ℕ) : Nonempty (PowerPartitions k n) := by
  refine ⟨⟨onesPartition n, ?_⟩⟩
  intro a ha
  have ha1 : a = 1 := (Multiset.mem_replicate.mp ha).2
  exact ⟨1, by decide, by simp [ha1]⟩

theorem maryPartitions_nonempty (m n : ℕ) : Nonempty (MaryPartitions m n) := by
  refine ⟨⟨onesPartition n, ?_⟩⟩
  intro a ha
  have ha1 : a = 1 := (Multiset.mem_replicate.mp ha).2
  exact ⟨0, by simp [ha1]⟩

theorem powerPartitionCount_pos (k n : ℕ) : 0 < powerPartitionCount k n :=
  Fintype.card_pos_iff.mpr (powerPartitions_nonempty k n)

theorem maryPartitionCount_pos (m n : ℕ) : 0 < maryPartitionCount m n :=
  Fintype.card_pos_iff.mpr (maryPartitions_nonempty m n)

theorem powerPartitionCount_zero (k : ℕ) : powerPartitionCount k 0 = 1 := by
  classical
  haveI : Nonempty (PowerPartitions k 0) := powerPartitions_nonempty k 0
  exact Fintype.card_eq_one_iff.mpr ⟨Classical.choice inferInstance, fun x => Subsingleton.elim _ _⟩

theorem powerPartitionCount_at_one (k : ℕ) : powerPartitionCount k 1 = 1 := by
  classical
  haveI : Nonempty (PowerPartitions k 1) := powerPartitions_nonempty k 1
  exact Fintype.card_eq_one_iff.mpr ⟨Classical.choice inferInstance, fun x => Subsingleton.elim _ _⟩

theorem maryPartitionCount_zero (m : ℕ) : maryPartitionCount m 0 = 1 := by
  classical
  haveI : Nonempty (MaryPartitions m 0) := maryPartitions_nonempty m 0
  exact Fintype.card_eq_one_iff.mpr ⟨Classical.choice inferInstance, fun x => Subsingleton.elim _ _⟩

theorem maryPartitionCount_at_one (m : ℕ) : maryPartitionCount m 1 = 1 := by
  classical
  haveI : Nonempty (MaryPartitions m 1) := maryPartitions_nonempty m 1
  exact Fintype.card_eq_one_iff.mpr ⟨Classical.choice inferInstance, fun x => Subsingleton.elim _ _⟩

/-- For `k = 1` this really counts all ordinary partitions of `n`. -/
theorem powerPartitionCount_exponent_one (n : ℕ) :
    powerPartitionCount 1 n = Fintype.card (Nat.Partition n) := by
  classical
  apply Fintype.card_congr
  exact {
    toFun := Subtype.val
    invFun := fun p => ⟨p, fun a ha => ⟨a, p.parts_pos ha, by simp⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- If every part is one then the partition is the unique all-ones multiset. -/
theorem partition_eq_ones_of_parts_eq_one {n : ℕ} (p : Nat.Partition n)
    (h : ∀ a ∈ p.parts, a = 1) : p = onesPartition n := by
  have hp : p.parts = Multiset.replicate p.parts.card 1 :=
    Multiset.eq_replicate_card.mpr h
  have hn : p.parts.card = n := by
    have hs := p.parts_sum
    rw [hp] at hs
    simpa using hs
  apply Nat.Partition.ext
  simpa [onesPartition, hn] using hp

/-- Below `2^k`, the only allowed positive `k`th power part is one. -/
theorem powerPartitionCount_eq_one_of_lt_two_pow (k n : ℕ) (h : n < 2 ^ k) :
    powerPartitionCount k n = 1 := by
  classical
  obtain ⟨u⟩ := powerPartitions_nonempty k n
  have heq (p : PowerPartitions k n) : p.val = onesPartition n := by
    apply partition_eq_ones_of_parts_eq_one
    intro a ha
    obtain ⟨j, hj, hpow⟩ := p.property a ha
    have hj1 : j = 1 := by
      by_contra hne
      have hj2 : 2 ≤ j := by omega
      have hb := Nat.pow_le_pow_left hj2 k
      have ha_le := p.val.le_of_mem_parts ha
      omega
    simp [hpow, hj1]
  apply Fintype.card_eq_one_iff.mpr
  exact ⟨u, fun p => Subtype.ext ((heq p).trans (heq u).symm)⟩

/-- The source's `p^{k ≥ 3}(4) = 1` example is checked without an admission. -/
theorem powerPartitionCount_at_four_of_three_le (k : ℕ) (hk : 3 ≤ k) :
    powerPartitionCount k 4 = 1 := by
  apply powerPartitionCount_eq_one_of_lt_two_pow
  have hpow : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  omega

/-- Two distinct binary partitions at size two: `1 + 1` and `2`.
A lower bound suffices for the source-table counterexample. -/
theorem maryPartitionCount_binary_two_gt_one : 1 < maryPartitionCount 2 2 := by
  classical
  let v : MaryPartitions 2 2 := ⟨Nat.Partition.indiscrete 2, by
    intro a ha
    have ha2 : a = 2 := by simpa using ha
    exact ⟨1, by simp [ha2]⟩⟩
  let w : MaryPartitions 2 2 := ⟨onesPartition 2, by
    intro a ha
    have ha1 : a = 1 := (Multiset.mem_replicate.mp ha).2
    exact ⟨0, by simp [ha1]⟩⟩
  apply Fintype.one_lt_card_iff.mpr
  refine ⟨v, w, ?_⟩
  intro heq
  have hcard := congrArg (fun p : MaryPartitions 2 2 => p.val.parts.card) heq
  norm_num [v, w, onesPartition] at hcard

/-- Weak neighbour log-concavity at a *positive* size index.
The positivity guard avoids interpreting truncated natural subtraction at zero. -/
def WeakLogConcaveAt (a : ℕ → ℕ) (n : ℕ) : Prop :=
  0 < n ∧ a (n - 1) * a (n + 1) ≤ a n ^ 2

/-- Source convention: every integer index strictly greater than `N`, NOT `≥ N`. -/
def LogConcaveAfter (a : ℕ → ℕ) (N : ℕ) : Prop :=
  ∀ n : ℕ, N < n → WeakLogConcaveAt a n

/-- Leastness over natural cutoffs, not merely an eventual upper bound. -/
def IsLeastLogConcavityCutoff (a : ℕ → ℕ) (N : ℕ) : Prop :=
  LogConcaveAfter a N ∧ ∀ M : ℕ, LogConcaveAfter a M → N ≤ M

/-- Exact graph of Table 3. The prose says `k ≤ 6`, but the printed table
specifies only `k = 2, …, 6`; the missing `k = 1` prose case is separately audited. -/
def PowerCutoffTable (k N : ℕ) : Prop :=
  (k = 2 ∧ N = 1041) ∨
  (k = 3 ∧ N = 15655) ∨
  (k = 4 ∧ N = 637854) ∨
  (k = 5 ∧ N = 2507860) ∨
  (k = 6 ∧ N = 35577568)

/-- The conjecture with Table 3 (source lines 486–499), including minimality.
This is an unproved conjecture, independent of the proved support lemmas. -/
theorem powerPartition_minimalCutoffs :
    ∀ k N : ℕ, PowerCutoffTable k N →
      IsLeastLogConcavityCutoff (powerPartitionCount k) N := by
  sorry

/-- Table headers order the size indices; the base of an m-ary partition
is a different parameter. Positivity is the requested domain of the claims. -/
def OrderedPositivePair (a b : ℕ) : Prop := 0 < a ∧ a ≤ b

/-- Every equality row of Table 2, before imposing its header. -/
def Table2EqualityRows (m n : ℕ) : Prop :=
  (m = 1 ∧ n ∈ ([1, 2, 4, 5, 6, 9, 10, 13, 14, 18, 22] : List ℕ)) ∨
  (m = 2 ∧ n ∈ ([4, 5, 9, 13] : List ℕ)) ∨
  (m = 3 ∧ n = 4) ∨
  (m = 4 ∧ n ∈ ([5, 6, 7] : List ℕ)) ∨
  (m = 5 ∧ n ∈ ([5, 6, 8, 11, 15] : List ℕ)) ∨
  (m = 6 ∧ n ∈ ([8, 10, 12, 14] : List ℕ)) ∨
  (m = 7 ∧ n ∈ ([8, 9, 12, 13, 19] : List ℕ))

/-- Every failure row of Table 2. The exclusion lists for `m = 2, 3`
include entries below the header range; they are retained verbatim. -/
def Table2FailureRows (m n : ℕ) : Prop :=
  (m = 1 ∧ n ∉ ([1, 2, 4, 5, 6, 9, 10, 13, 14, 18, 22] : List ℕ)) ∨
  (m = 2 ∧ n ∉ ([1, 4, 5, 9, 13] : List ℕ)) ∨
  (m = 3 ∧ n ∉ ([1, 2, 4] : List ℕ)) ∨
  (m = 5 ∧ n = 7) ∨
  (m = 6 ∧ n ∈ ([6, 7, 11, 15] : List ℕ)) ∨
  (m = 7 ∧ n ∈ ([7, 10, 11, 14, 15] : List ℕ))

def Table2Equality (m n : ℕ) : Prop := OrderedPositivePair m n ∧ Table2EqualityRows m n

def Table2Failure (m n : ℕ) : Prop := OrderedPositivePair m n ∧ Table2FailureRows m n

/-- The *whole* square classification asserted in the conjecture labelled
`p^k(n)_conj` (source lines 466–484): equality
iff in the equality table, and strict failure iff in the failure table.
A definition of the proposition, not a proof or an axiom asserting it. -/
def squareTableClaim : Prop :=
  ∀ m n : ℕ, OrderedPositivePair m n →
    (powerPartitionCount 2 m * powerPartitionCount 2 n = powerPartitionCount 2 (m + n) ↔
      Table2Equality m n) ∧
    (powerPartitionCount 2 m * powerPartitionCount 2 n < powerPartitionCount 2 (m + n) ↔
      Table2Failure m n)

/-- Source conjecture labelled `p^k(n)_conj`, Table 2, lines 466–484.
This is an admission, not a checked proof.
No theorem asserting the known-false m-ary table is introduced. -/
theorem square_table_conjecture : squareTableClaim := by
  sorry

/-- Every equality row of Table 4, *literally as printed*. In particular the
`m = 3, α = 8, β = 7` entry and parts of the last `m = 5` row contradict the
header `β ≥ α`. Do NOT symmetrize those entries. -/
def Table4EqualityRows (m α β : ℕ) : Prop :=
  (m = 2 ∧ (
    (α = 1 ∧ β % 2 = 0) ∨
    (α = 2 ∧ β ∈ ([2, 3] : List ℕ)) ∨
    (α = 3 ∧ β = 9))) ∨
  (m = 3 ∧ (
    (α = 1 ∧ β % 3 ∈ ([0, 1] : List ℕ)) ∨
    (α = 2 ∧ β % 3 = 0) ∨
    (α = 8 ∧ β ∈ ([7, 8] : List ℕ)))) ∨
  (m = 4 ∧ (
    (α = 1 ∧ β % 4 ∈ ([0, 1, 2] : List ℕ)) ∨
    (α = 2 ∧ β % 4 ∈ ([0, 1] : List ℕ)) ∨
    (α = 3 ∧ β % 4 = 0) ∨
    (α = 5 ∧ β ∈ ([7, 11, 15] : List ℕ)) ∨
    (α = 6 ∧ β ∈ ([6, 7, 10, 11, 14, 15] : List ℕ)) ∨
    (α = 7 ∧ β ∈ ([7, 9, 10, 11, 13, 14, 15] : List ℕ)))) ∨
  (m = 5 ∧ (
    (α = 1 ∧ β % 5 ∈ ([0, 1, 2, 3] : List ℕ)) ∨
    (α = 2 ∧ β % 5 ∈ ([0, 1, 2] : List ℕ)) ∨
    (α = 3 ∧ β % 5 ∈ ([0, 1] : List ℕ)) ∨
    (α = 4 ∧ β % 5 = 0) ∨
    (7 ≤ α ∧ α ≤ 9 ∧ 6 ≤ β ∧ β ≤ 9)))

/-- Every failure row of Table 4, before its header restriction. This retains
`m = 3, α = 5, β = 4`, and the empty binary `α = 1` failure cell stays empty. -/
def Table4FailureRows (m α β : ℕ) : Prop :=
  (m = 2 ∧ α = 3 ∧ β ∈ ([3, 5, 7] : List ℕ)) ∨
  (m = 3 ∧ (
    (α = 1 ∧ β % 3 = 2) ∨
    (α = 2 ∧ β % 3 ∈ ([1, 2] : List ℕ)) ∨
    (α = 4 ∧ β = 8) ∨
    (α = 5 ∧ β ∈ ([4, 5, 7, 8] : List ℕ)))) ∨
  (m = 4 ∧ (
    (α = 1 ∧ β % 4 = 3) ∨
    (α = 2 ∧ β % 4 ∈ ([2, 3] : List ℕ)) ∨
    (α = 3 ∧ β % 4 ∈ ([1, 2, 3] : List ℕ)))) ∨
  (m = 5 ∧ (
    (α = 1 ∧ β % 5 = 4) ∨
    (α = 2 ∧ β % 5 ∈ ([3, 4] : List ℕ)) ∨
    (α = 3 ∧ β % 5 ∈ ([2, 3, 4] : List ℕ)) ∨
    (α = 4 ∧ β % 5 ∈ ([1, 2, 3, 4] : List ℕ))))

def Table4Equality (m α β : ℕ) : Prop :=
  OrderedPositivePair α β ∧ Table4EqualityRows m α β

def Table4Failure (m α β : ℕ) : Prop :=
  OrderedPositivePair α β ∧ Table4FailureRows m α β

/-- The whole literal Table 4 classification (source conjecture labelled
`m-ary partition`, lines 558–602).
There is intentionally no admitted theorem asserting this proposition. -/
def maryTableClaim : Prop :=
  ∀ m : ℕ, 2 ≤ m → m ≤ 5 → ∀ α β : ℕ, OrderedPositivePair α β →
    (maryPartitionCount m α * maryPartitionCount m β = maryPartitionCount m (α + β) ↔
      Table4Equality m α β) ∧
    (maryPartitionCount m α * maryPartitionCount m β < maryPartitionCount m (α + β) ↔
      Table4Failure m α β)

/-- Literal Table 4 omits binary failure at `(α, β) = (1, 1)`.
This refutes the printed classification, not a symmetrized or repaired version. -/
theorem not_maryTableClaim : ¬ maryTableClaim := by
  intro h
  have hfail := (h 2 (by decide) (by decide) 1 1 ⟨by decide, by decide⟩).2
  have hlt : maryPartitionCount 2 1 * maryPartitionCount 2 1 <
      maryPartitionCount 2 (1 + 1) := by
    simpa only [maryPartitionCount_at_one, one_mul] using maryPartitionCount_binary_two_gt_one
  have hrow := (hfail.mp hlt).2
  norm_num [Table4FailureRows] at hrow

#print powerPartitionCount
#print maryPartitionCount
#print WeakLogConcaveAt
#print IsLeastLogConcavityCutoff
#print squareTableClaim
#print maryTableClaim
#check @powerPartition_minimalCutoffs
#check @square_table_conjecture
#check @not_maryTableClaim

#print axioms partition_eq_ones_of_parts_eq_one
#print axioms powerPartitionCount_eq_one_of_lt_two_pow
#print axioms powerPartitionCount_at_four_of_three_le
#print axioms maryPartitionCount_binary_two_gt_one
#print axioms not_maryTableClaim
#print axioms powerPartitionCount_eq_restricted_card
#print axioms maryPartitionCount_eq_restricted_card
#print axioms powerPartitions_nonempty
#print axioms maryPartitions_nonempty
#print axioms powerPartitionCount_pos
#print axioms maryPartitionCount_pos
#print axioms powerPartitionCount_zero
#print axioms powerPartitionCount_at_one
#print axioms maryPartitionCount_zero
#print axioms maryPartitionCount_at_one
#print axioms powerPartitionCount_exponent_one
#print axioms powerPartition_minimalCutoffs
#print axioms square_table_conjecture

end Sorry.Enumerative.RoyPartitionClaims
