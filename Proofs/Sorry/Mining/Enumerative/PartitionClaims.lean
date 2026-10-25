/-
# Power-partition cutoffs and literal partition-table claims

Source: Arindam Roy, *Log-concavity And The Multiplicative Properties of Restricted Partition Functions*,
arXiv:2404.03153v4 (10 May 2025), `paper.tex`, lines 440–624,
SHA256 `350b291c53d0ecb0b1ca5b8590b9fab50d6001578ca44718a8a78bf450ea6a8e`.

The counts below count actual (unlabelled, unordered) partitions, not a recurrence.
Only `powerPartition_minimalCutoffs` and `square_table_conjecture` are admitted.
The table claims are also exposed as propositions; the m-ary table is not
asserted as a theorem, since its printed classification is false.
The m-ary family already occurs as `BirchErdosQaryPartition.qary` in
`Proofs/Enumerative/BirchErdosQaryPartition.lean`; it is not a new family here.
See `LeanChecks.md` beside this file for the source audit and blockers.
-/
import Mathlib

set_option autoImplicit false

namespace Mining.Enumerative.PartitionClaims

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

end Mining.Enumerative.PartitionClaims
