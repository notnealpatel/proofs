/-
Rank-window costs for the least-root visibility rule. All geometric and cost
inequalities use integers; only finite cardinalities use natural subtraction.
No mean-height or asymptotic bound is asserted.
-/
module

public import Combinatorics.A400000RankedWitness
public import Combinatorics.A400000WeightedRankCost

@[expose] public section

set_option autoImplicit false

namespace Candidates.A400000GreedyVisibility

/-- Visible sources strictly left of a spatial cut. -/
noncomputable def leftVisibleIndices (l : List ℕ) (k h : ℕ) : Finset ℕ := by
  classical
  exact (visibleIndices l h).filter (· < k)

@[simp] theorem mem_leftVisibleIndices (l : List ℕ) (k h i : ℕ) :
    i ∈ leftVisibleIndices l k h ↔ Visible l h i ∧ i < k := by
  classical
  simp [leftVisibleIndices]

theorem leftVisibleIndices_mono (l : List ℕ) (k : ℕ) :
    Monotone (leftVisibleIndices l k) := by
  intro h H hh i hi
  rcases (mem_leftVisibleIndices _ _ _ _).1 hi with ⟨hv, hik⟩
  exact (mem_leftVisibleIndices _ _ _ _).2 ⟨visible_mono l hh hv, hik⟩

/-- At most `length-k` sources can lie on or to the right of the cut. -/
theorem count_le_left_card_add (l : List ℕ) (k h : ℕ) :
    count l h ≤ (leftVisibleIndices l k h).card + (l.length - k) := by
  classical
  have hsub : ((visibleIndices l h).filter (fun i => ¬ i < k)) ⊆
      Finset.Ico k l.length := by
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hi, hik⟩
    have hv := (mem_visibleIndices _ _ _).1 hi
    exact Finset.mem_Ico.mpr ⟨by omega, hv.1⟩
  have hcard := Finset.card_le_card hsub
  have hsplit := (visibleIndices l h).card_filter_add_card_filter_not (· < k)
  simpa only [Nat.card_Ico] using
    (show count l h ≤ (leftVisibleIndices l k h).card +
      (Finset.Ico k l.length).card by
      unfold count leftVisibleIndices
      omega)

/-- A left source visible at trial `d+p` pays the corresponding geometric
rank cost. The index `p` is an activation rank, not a spatial order. -/
theorem visible_rank_height_cost (l : List ℕ) {k i p : ℕ}
    (hik : i < k) (hkn : k < l.length)
    (hv : Visible l (l.length - k + p) i) :
    ((l.length : ℤ) - k) * (l.getD k 0 : ℤ) +
      ((k : ℤ) - i) * ((l.getD k 0 : ℤ) - ((l.length : ℤ) - k) - p) ≤
    ((l.length : ℤ) - k) * (l.getD i 0 : ℤ) := by
  have hc := hv.2 k hik hkn
  have hd : ((l.length - k : ℕ) : ℤ) = (l.length : ℤ) - k := by
    exact Nat.cast_sub hkn.le
  push_cast at hc
  rw [hd] at hc
  nlinarith

/-- Rank-preserving sources to the left of a cut. At trial `d+p`, at most
`d` visible sources are excluded by the cut; choosing outside the `p` earlier
choices gives distinct sources without imposing any spatial ordering. -/
theorem exists_window_ranked_sources (l : List ℕ) (k q : ℕ)
    (hq : ∀ p < q, l.length - k + p < nextHeight l) :
    ∃ f : Fin q → ℕ, Function.Injective f ∧
      ∀ p, Visible l (l.length - k + p.val) (f p) ∧ f p < k := by
  have hc : ∀ p < q, p < (leftVisibleIndices l k (l.length - k + p)).card := by
    intro p hp
    have hlo := lt_count_of_lt_nextHeight l (hq p hp)
    have hhi := count_le_left_card_add l k (l.length - k + p)
    omega
  have hmono : Monotone (fun p => leftVisibleIndices l k (l.length - k + p)) := by
    intro p P hp
    exact leftVisibleIndices_mono l k (Nat.add_le_add_left hp _)
  obtain ⟨f, hf, hmem⟩ := exists_ranked_selection _ hmono q hc
  exact ⟨f, hf, fun p => (mem_leftVisibleIndices _ _ _ _).1 (hmem p)⟩

/-- Every least-root trial admits an injective family, one witness at each
successive trial height. No threshold tie-breaking or spatial sort is used. -/
theorem exists_least_root_ranked_sources (l : List ℕ) :
    ∃ f : Fin (nextHeight l) → ℕ, Function.Injective f ∧
      ∀ p, Visible l p.val (f p) := by
  obtain ⟨f, hf, hmem⟩ := exists_ranked_selection (visibleIndices l)
    (fun _ _ hh => visibleIndices_mono l hh) (nextHeight l)
    (fun p hp => lt_count_of_lt_nextHeight l hp)
  exact ⟨f, hf, fun p => (mem_visibleIndices _ _ _).1 (hmem p)⟩

/-- The cost of any injective family of left sources is bounded by the
whole nonnegative prefix cost. -/
theorem sum_injective_left_le (l : List ℕ) (k q : ℕ) (f : Fin q → ℕ)
    (hf : Function.Injective f) (hk : ∀ p, f p < k) :
    (∑ p : Fin q, (l.getD (f p) 0 : ℤ)) ≤
      ∑ j ∈ Finset.range k, (l.getD j 0 : ℤ) := by
  classical
  have hsub : Finset.univ.image f ⊆ Finset.range k := by
    intro j hj
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (hk p)
  calc
    _ = ∑ j ∈ Finset.univ.image f, (l.getD j 0 : ℤ) := by
      rw [Finset.sum_image]
      intro a _ b _ hab
      exact hf hab
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

/-- Summing the geometric rank inequalities costs no ordering assumption on
source positions. -/
theorem ranked_sources_cost_sum (l : List ℕ) {k q : ℕ} (hkn : k < l.length)
    (f : Fin q → ℕ) (hf : Function.Injective f)
    (hv : ∀ p, Visible l (l.length - k + p.val) (f p) ∧ f p < k) :
    (q : ℤ) * ((l.length : ℤ) - k) * (l.getD k 0 : ℤ) +
        (∑ p : Fin q, ((k : ℤ) - f p) *
          ((l.getD k 0 : ℤ) - ((l.length : ℤ) - k) - p.val)) ≤
      ((l.length : ℤ) - k) * (∑ j ∈ Finset.range k, (l.getD j 0 : ℤ)) := by
  classical
  calc
    _ = ∑ p : Fin q, (((l.length : ℤ) - k) * (l.getD k 0 : ℤ) +
        ((k : ℤ) - f p) * ((l.getD k 0 : ℤ) - ((l.length : ℤ) - k) - p.val)) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    _ ≤ ∑ p : Fin q, ((l.length : ℤ) - k) * (l.getD (f p) 0 : ℤ) := by
      apply Finset.sum_le_sum
      intro p _
      exact visible_rank_height_cost l (hv p).2 hkn (hv p).1
    _ = ((l.length : ℤ) - k) * (∑ p : Fin q, (l.getD (f p) 0 : ℤ)) := by
      rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_injective_left_le l k q f hf (fun p => (hv p).2)) (by omega)

/-- Division-free window cost. Here `d` is the distance from the cut to the
observer, `M` is the height at the cut, and `ell` is the retained rank count.
The prefix sum is strictly left of `k`; in particular, it excludes `M`. -/
theorem rank_window_cost (l : List ℕ) (k : ℕ) (hkn : k < l.length) :
    let d := l.length - k
    let M := l.getD k 0
    let ell := min (nextHeight l) M - d
    6 * (d : ℤ) * (∑ j ∈ Finset.range k, (l.getD j 0 : ℤ)) ≥
      6 * (d : ℤ) * (ell : ℤ) * (M : ℤ) +
        (ell : ℤ) * ((ell : ℤ) + 1) *
          (3 * (M : ℤ) - 3 * (d : ℤ) - 2 * (ell : ℤ) + 2) := by
  classical
  let d := l.length - k
  let M := l.getD k 0
  let q := min (nextHeight l) M - d
  change 6 * (d : ℤ) * (∑ j ∈ Finset.range k, (l.getD j 0 : ℤ)) ≥
    6 * (d : ℤ) * (q : ℤ) * (M : ℤ) +
      (q : ℤ) * ((q : ℤ) + 1) * (3 * (M : ℤ) - 3 * (d : ℤ) - 2 * (q : ℤ) + 2)
  by_cases hq0 : q = 0
  · simp only [hq0, Nat.cast_zero, mul_zero, zero_add, zero_mul, add_zero]
    positivity
  have hqm : d + q = min (nextHeight l) M := by
    dsimp [q] at hq0 ⊢
    omega
  have hmA := Nat.min_le_left (nextHeight l) M
  have hmM := Nat.min_le_right (nextHeight l) M
  have htrial : ∀ p < q, l.length - k + p < nextHeight l := by
    intro p hp
    change d + p < nextHeight l
    omega
  obtain ⟨f, hf, hv⟩ := exists_window_ranked_sources l k q htrial
  let u : Fin q → ℤ := fun p => (k : ℤ) - f p
  have hu : ∀ p, 0 < u p := by
    intro p
    have hp := (hv p).2
    dsimp [u]
    omega
  have huinj : Function.Injective u := by
    intro p r hpr
    apply hf
    have heq : (f p : ℤ) = (f r : ℤ) := by
      dsimp [u] at hpr
      linarith
    exact_mod_cast heq
  have hB : (q : ℤ) ≤ (M : ℤ) - (d : ℤ) := by omega
  have hw := weighted_rank_cost q ((M : ℤ) - (d : ℤ)) hB u hu huinj
  have hc := ranked_sources_cost_sum l hkn f hf hv
  have hd : (l.length : ℤ) - k = (d : ℤ) := by
    dsimp [d]
    omega
  rw [hd] at hc
  change (q : ℤ) * (d : ℤ) * (M : ℤ) +
      (∑ p : Fin q, u p * ((M : ℤ) - (d : ℤ) - p.val)) ≤
    (d : ℤ) * (∑ j ∈ Finset.range k, (l.getD j 0 : ℤ)) at hc
  nlinarith only [hw, hc]

/-- Adjacent cubic rank cost, including the case of a zero minimum height.
The sum now includes the predecessor height `b`. All subtraction in the
polynomial is integer subtraction. -/
theorem adjacent_rank_cost (l : List ℕ) (k : ℕ) (hlen : l.length = k + 1) :
    let b := l.getD k 0
    let m := min (nextHeight l) b
    6 * (∑ j ∈ Finset.range l.length, (l.getD j 0 : ℤ)) ≥
      6 * (m : ℤ) * (b : ℤ) +
        (m : ℤ) * ((m : ℤ) - 1) * (3 * (b : ℤ) - 2 * (m : ℤ) + 1) := by
  classical
  let b := l.getD k 0
  let m := min (nextHeight l) b
  change 6 * (∑ j ∈ Finset.range l.length, (l.getD j 0 : ℤ)) ≥
    6 * (m : ℤ) * (b : ℤ) +
      (m : ℤ) * ((m : ℤ) - 1) * (3 * (b : ℤ) - 2 * (m : ℤ) + 1)
  by_cases hm0 : m = 0
  · simp only [hm0, Nat.cast_zero, mul_zero, zero_mul, zero_add]
    positivity
  have hd : l.length - k = 1 := by omega
  have hcast : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
  have hw := rank_window_cost l k (by omega)
  change 6 * ((l.length - k : ℕ) : ℤ) *
      (∑ j ∈ Finset.range k, (l.getD j 0 : ℤ)) ≥
    6 * ((l.length - k : ℕ) : ℤ) *
        ((m - (l.length - k) : ℕ) : ℤ) * (b : ℤ) +
      ((m - (l.length - k) : ℕ) : ℤ) *
        (((m - (l.length - k) : ℕ) : ℤ) + 1) *
        (3 * (b : ℤ) - 3 * ((l.length - k : ℕ) : ℤ) -
          2 * ((m - (l.length - k) : ℕ) : ℤ) + 2) at hw
  rw [hd, hcast] at hw
  rw [hlen, Finset.sum_range_succ]
  change 6 * ((∑ j ∈ Finset.range k, (l.getD j 0 : ℤ)) + (b : ℤ)) ≥ _
  norm_num only [Nat.cast_one] at hw
  nlinarith only [hw]

/-- A nondecreasing adjacent step forces cubic cost in its predecessor.
This is a finite prefix estimate, not a mean-height bound. -/
theorem adjacent_cubic_cost (l : List ℕ) (k : ℕ) (hlen : l.length = k + 1)
    (hstep : l.getD k 0 ≤ nextHeight l) :
    6 * (∑ j ∈ Finset.range l.length, (l.getD j 0 : ℤ)) ≥
      6 * (l.getD k 0 : ℤ) ^ 2 + (l.getD k 0 : ℤ) ^ 3 - (l.getD k 0 : ℤ) := by
  have h := adjacent_rank_cost l k hlen
  dsimp only at h
  rw [Nat.min_eq_right hstep] at h
  nlinarith only [h]

/-- The window cost for the canonical zero-indexed greedy sequence. -/
theorem term_rank_window_cost (n k : ℕ) (hkn : k < n) :
    let d := n - k
    let M := term k
    let ell := min (term n) M - d
    6 * (d : ℤ) * (∑ j ∈ Finset.range k, (term j : ℤ)) ≥
      6 * (d : ℤ) * (ell : ℤ) * (M : ℤ) +
        (ell : ℤ) * ((ell : ℤ) + 1) *
          (3 * (M : ℤ) - 3 * (d : ℤ) - 2 * (ell : ℤ) + 2) := by
  have hw := rank_window_cost (prefixTerms n) k (by simpa using hkn)
  have hget : (prefixTerms n).getD k 0 = term k := by
    simp [prefixTerms_eq, hkn]
  have hsum : (∑ j ∈ Finset.range k, ((prefixTerms n).getD j 0 : ℤ)) =
      ∑ j ∈ Finset.range k, (term j : ℤ) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjn : j < n := lt_trans (Finset.mem_range.mp hj) hkn
    simp [prefixTerms_eq, hjn]
  dsimp only at hw ⊢
  rw [prefixTerms_length, hget, hsum] at hw
  exact hw

/-- Canonical adjacent cost. The sum through index `n` includes the
predecessor `term n`, and the observer is the next point `term (n+1)`. -/
theorem term_adjacent_rank_cost (n : ℕ) :
    let b := term n
    let m := min (term (n + 1)) b
    6 * (∑ j ∈ Finset.range (n + 1), (term j : ℤ)) ≥
      6 * (m : ℤ) * (b : ℤ) +
        (m : ℤ) * ((m : ℤ) - 1) * (3 * (b : ℤ) - 2 * (m : ℤ) + 1) := by
  have h := adjacent_rank_cost (prefixTerms (n + 1)) n (by simp)
  have hget : (prefixTerms (n + 1)).getD n 0 = term n := by
    simp [prefixTerms_eq]
  have hsum : (∑ j ∈ Finset.range (n + 1),
      ((prefixTerms (n + 1)).getD j 0 : ℤ)) =
      ∑ j ∈ Finset.range (n + 1), (term j : ℤ) := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [prefixTerms_eq, Finset.mem_range.mp hj]
  dsimp only at h ⊢
  rw [prefixTerms_length, hget, hsum] at h
  exact h

/-- A nondecreasing canonical step has cubic prefix cost. -/
theorem term_adjacent_cubic_cost (n : ℕ) (hstep : term n ≤ term (n + 1)) :
    6 * (∑ j ∈ Finset.range (n + 1), (term j : ℤ)) ≥
      6 * (term n : ℤ) ^ 2 + (term n : ℤ) ^ 3 - (term n : ℤ) := by
  have h := term_adjacent_rank_cost n
  dsimp only at h
  rw [Nat.min_eq_right hstep] at h
  nlinarith only [h]

end Candidates.A400000GreedyVisibility
