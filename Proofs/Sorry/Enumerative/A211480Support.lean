import Sorry.Enumerative.A211480Claims
import Sorry.Enumerative.A211480Lattice
import Enumerative.PartitionConjugation

/-!
A211480: proved partition/conjugation/multiplicity bridge.

For total k+3, conjugation exchanges exactly three positive parts with
largest part exactly three. This module uses the existing exact-count theorem
`PartitionConjugation.card_card_parts_eq_eq_card_sup_parts_eq`; it does not
redefine the source partition count. A largest-part-three partition maps to
(count(1),count(2),count(3)−1) in `coinTriples k`. Its inverse has multiset
replicate r 1 + replicate s 2 + replicate (t+1) 3. Positivity of the third
multiplicity makes the subtraction reversible. Reconstruction by counts
uses positivity of every part and the upper bound three to eliminate every
other value; this supplies injectivity, not merely equality of sums.

`card_sup_three_eq_coinCount` proves the cardinality identity for every k.
`threePartCount_eq_coinCount` consequently proves T(n) = P(4n−1) for n ≥ 1,
where total 4n+2 = (4n−1)+3. The positive hypothesis is essential: at n = 0,
T(0) = 0 but P(0) = 1 because of natural truncated subtraction. The zero
source case is handled separately in `A211480Checks`. These supports do not
invoke the admitted structural conjecture. The signed-box shift/decomposition
and residue cancellation, described in `A211480Claims`, remain unpaid.
-/

set_option autoImplicit false

namespace Sorry.Enumerative.A211480Support
open Sorry.Enumerative.A211480 Sorry.Enumerative.A211480Lattice

lemma parts_eq_replicate_counts {N : ℕ} (p : Nat.Partition N) (h : p.parts.sup = 3) :
    p.parts = Multiset.replicate (p.parts.count 1) 1 +
      Multiset.replicate (p.parts.count 2) 2 +
      Multiset.replicate (p.parts.count 3) 3 := by
  ext a
  by_cases h1 : a = 1
  · subst a; simp [Multiset.count_replicate]
  by_cases h2 : a = 2
  · subst a; simp [Multiset.count_replicate]
  by_cases h3 : a = 3
  · subst a; simp [Multiset.count_replicate]
  have ha : a ∉ p.parts := by
    intro ha
    have hpos := p.parts_pos ha
    have hle := Multiset.le_sup ha
    omega
  have h1' : 1 ≠ a := Ne.symm h1
  have h2' : 2 ≠ a := Ne.symm h2
  have h3' : 3 ≠ a := Ne.symm h3
  simp [Multiset.count_eq_zero.mpr ha, Multiset.count_replicate, h1', h2', h3']

lemma count_three_pos {N : ℕ} (p : Nat.Partition N) (h : p.parts.sup = 3) :
    0 < p.parts.count 3 := by
  rw [Multiset.count_pos]
  by_contra hmem
  have hle : p.parts.sup ≤ 2 := Multiset.sup_le.2 fun a ha => by
    have hpos := p.parts_pos ha
    have h3 : a ≠ 3 := by intro ha3; subst a; exact hmem ha
    have hs := Multiset.le_sup ha
    omega
  omega

lemma count_equation {k : ℕ} (p : Nat.Partition (k + 3)) (h : p.parts.sup = 3) :
    p.parts.count 1 + 2 * p.parts.count 2 + 3 * (p.parts.count 3 - 1) = k := by
  have hparts := parts_eq_replicate_counts p h
  have hsum := p.parts_sum
  rw [hparts] at hsum
  simp only [Multiset.sum_add, Multiset.sum_replicate] at hsum
  simp at hsum
  have hpos := count_three_pos p h
  omega

private def counts (N : ℕ) (p : Nat.Partition N) : ℕ × ℕ × ℕ :=
  (p.parts.count 1, p.parts.count 2, p.parts.count 3 - 1)

lemma counts_mem_coinTriples {k : ℕ} (p : Nat.Partition (k + 3)) (h : p.parts.sup = 3) :
    counts (k + 3) p ∈ coinTriples k := by
  have heq := count_equation p h
  rw [coinTriples, Finset.mem_filter]
  constructor
  · simp [counts]
    omega
  · exact heq

lemma counts_injective {k : ℕ} {p q : Nat.Partition (k + 3)}
    (hp : p.parts.sup = 3) (hq : q.parts.sup = 3)
    (heq : counts (k + 3) p = counts (k + 3) q) : p = q := by
  have hp3 := count_three_pos p hp
  have hq3 := count_three_pos q hq
  have h1 : p.parts.count 1 = q.parts.count 1 := congrArg Prod.fst heq
  have h2 : p.parts.count 2 = q.parts.count 2 := congrArg (fun x => x.2.1) heq
  have h3sub : p.parts.count 3 - 1 = q.parts.count 3 - 1 := congrArg (fun x => x.2.2) heq
  have h3 : p.parts.count 3 = q.parts.count 3 := by omega
  apply Nat.Partition.ext
  rw [parts_eq_replicate_counts p hp, parts_eq_replicate_counts q hq, h1, h2, h3]

private def partitionOfCoin (k r s t : ℕ) (h : r + 2 * s + 3 * t = k) : Nat.Partition (k + 3) where
  parts := Multiset.replicate r 1 + Multiset.replicate s 2 + Multiset.replicate (t + 1) 3
  parts_pos := by
    intro a ha
    simp only [Multiset.mem_add, Multiset.mem_replicate] at ha
    rcases ha with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega
  parts_sum := by simp; omega

lemma counts_surjective {k : ℕ} (q : ℕ × ℕ × ℕ) (hq : q ∈ coinTriples k) :
    ∃ p ∈ (Finset.univ.filter fun p : Nat.Partition (k + 3) => p.parts.sup = 3),
      counts (k + 3) p = q := by
  rcases q with ⟨r, s, t⟩
  rw [coinTriples, Finset.mem_filter] at hq
  let p := partitionOfCoin k r s t hq.2
  refine ⟨p, ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply Nat.le_antisymm
    · apply Multiset.sup_le.2
      intro a ha
      simp only [p, partitionOfCoin, Multiset.mem_add, Multiset.mem_replicate] at ha
      rcases ha with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega
    · apply Multiset.le_sup
      simp [p, partitionOfCoin]
  · simp [counts, p, partitionOfCoin, Multiset.count_replicate]

/-- Partitions of `k+3` with largest part exactly three are counted by
solutions of `r + 2s + 3t = k`. -/
theorem card_sup_three_eq_coinCount (k : ℕ) :
    (Finset.univ.filter fun p : Nat.Partition (k + 3) => p.parts.sup = 3).card = coinCount k := by
  unfold coinCount
  apply Finset.card_bij (fun p _ => counts (k + 3) p)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact counts_mem_coinTriples p hp
  · intro p hp q hq heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    exact counts_injective hp hq heq
  · intro q hq
    rcases counts_surjective q hq with ⟨p, hp, heq⟩
    exact ⟨p, hp, heq⟩

/-- The actual three-part partition count is the stated coin count. -/
theorem threePartCount_eq_coinCount (n : ℕ) (hn : 1 ≤ n) :
    threePartCount n = coinCount (4 * n - 1) := by
  unfold threePartCount threePartPartitions
  rw [PartitionConjugation.card_card_parts_eq_eq_card_sup_parts_eq]
  have hsize : 4 * n + 2 = (4 * n - 1) + 3 := by omega
  rw [hsize, card_sup_three_eq_coinCount]

end Sorry.Enumerative.A211480Support
